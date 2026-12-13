-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P03_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:52:07.272851+00:00
-- url     : https://prove2.me/submissions/c2b7c27b-4696-4d64-8c36-1c2ae31e36d2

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_64_p0 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 226265092 285167293) (.lf 226265092 285167293)) (.lf 268166035 337543471)) (.spT (.spC (.lf 217035668 274299486) (.lf 217035668 274299486)) (.lf 258423865 327801302))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_64_p1 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 211043483 269151692) (.lf 211043483 269151692)) (.lf 250705948 320565997)) (.spT (.spC (.lf 204885067 262838844) (.lf 204885067 262838844)) (.lf 243956172 314298349))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_64_p2 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 203037566 258740434) (.lf 203037566 258740434)) (.lf 240637115 308559837)) (.spT (.spC (.lf 200918019 254583636) (.lf 200918019 254583636)) (.lf 239232618 304112264))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_64_p3 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 200135663 252213195) (.lf 200135663 252213195)) (.lf 238301069 300618100)) (.spT (.spC (.lf 199745155 249517778) (.lf 199745155 249517778)) (.lf 237836091 297828234))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_64 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 226265092 285167293) (.lf 226265092 285167293)) (.lf 268166035 337543471)) (.spT (.spC (.lf 217035668 274299486) (.lf 217035668 274299486)) (.lf 258423865 327801302))) (.spC (.spT (.spC (.lf 211043483 269151692) (.lf 211043483 269151692)) (.lf 250705948 320565997)) (.spT (.spC (.lf 204885067 262838844) (.lf 204885067 262838844)) (.lf 243956172 314298349)))) (.spC (.spC (.spT (.spC (.lf 203037566 258740434) (.lf 203037566 258740434)) (.lf 240637115 308559837)) (.spT (.spC (.lf 200918019 254583636) (.lf 200918019 254583636)) (.lf 239232618 304112264))) (.spC (.spT (.spC (.lf 200135663 252213195) (.lf 200135663 252213195)) (.lf 238301069 300618100)) (.spT (.spC (.lf 199745155 249517778) (.lf 199745155 249517778)) (.lf 237836091 297828234))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B4_sub_64_p0 c4_B4_sub_64_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B4_sub_64_p2 c4_B4_sub_64_p3))

private theorem c4_B4_sub_65_p0 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 427125080 547057831) (.spT (.lf 380212752 486980332) (.lf 420451251 538715545))) (.spC (.lf 585319555 763586518) (.lf 585319555 763586518))) (.spT (.spC (.lf 401707950 519798608) (.lf 401707950 519798608)) (.lf 554917494 725323605))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_65_p1 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 389555396 505268570) (.lf 389555396 505268570)) (.lf 533835173 705456760)) (.spT (.spC (.lf 387660672 494075659) (.lf 387660672 494075659)) (.lf 459449685 590990827))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_65 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 427125080 547057831) (.spT (.lf 380212752 486980332) (.lf 420451251 538715545))) (.spC (.lf 585319555 763586518) (.lf 585319555 763586518))) (.spT (.spC (.lf 401707950 519798608) (.lf 401707950 519798608)) (.lf 554917494 725323605))) (.spC (.spT (.spC (.lf 389555396 505268570) (.lf 389555396 505268570)) (.lf 533835173 705456760)) (.spT (.spC (.lf 387660672 494075659) (.lf 387660672 494075659)) (.lf 459449685 590990827)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B4_sub_65_p0 c4_B4_sub_65_p1)

private theorem c4_B4_sub_66_p0 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 737813464 983745512) (.lf 814138994 1095053578)) (.spT (.lf 708017151 934849469) (.lf 781260304 1035558805))) (.spC (.lf 1081075463 1487156017) (.lf 1081075463 1487156017))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_66_p1 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.lf 740512639 995416255) (.spT (.lf 672400301 885304321) (.lf 741958953 983845745))) (.spC (.lf 1011348280 1393098968) (.lf 1011348280 1393098968))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_66 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 737813464 983745512) (.lf 814138994 1095053578)) (.spT (.lf 708017151 934849469) (.lf 781260304 1035558805))) (.spC (.lf 1081075463 1487156017) (.lf 1081075463 1487156017))) (.spT (.spC (.lf 740512639 995416255) (.spT (.lf 672400301 885304321) (.lf 741958953 983845745))) (.spC (.lf 1011348280 1393098968) (.lf 1011348280 1393098968)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B4_sub_66_p0 c4_B4_sub_66_p1)

private theorem c4_B4_sub_67_p0 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.spC (.lf 1344722242 1914032835) (.lf 1344722242 1914032835)) (.lf 1597575996 2350780230)) (.spT (.lf 1282147322 1786681206) (.lf 1414783252 1974582106))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_67_p1 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.lf 1818619866 2770124663) (.spC (.lf 2065313812 3321833019) (.lf 2037457942 3196481603))) (.lf 1887231698 2728911127)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_67 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1344722242 1914032835) (.lf 1344722242 1914032835)) (.lf 1597575996 2350780230)) (.spT (.lf 1282147322 1786681206) (.lf 1414783252 1974582106))) (.spC (.spT (.lf 1818619866 2770124663) (.spC (.lf 2065313812 3321833019) (.lf 2037457942 3196481603))) (.lf 1887231698 2728911127))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B4_sub_67_p0 c4_B4_sub_67_p1)

theorem c4_B4_bot_s1_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B4_sub_69_p0 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18371586 18371586) (.lf 18552989 22636865)) (.spT (.lf 18328744 18328744) (.lf 18516788 22582563))) (.lf 28213204 34452196)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_69_p1 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18286237 18286237) (.lf 18497407 22525504)) (.spT (.lf 18244061 18244061) (.lf 18443531 22480607))) (.lf 28221747 34434754)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_69_p2 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18202214 18202214) (.lf 18407438 22429049)) (.spT (.lf 18160691 18160691) (.lf 18389532 22375331))) (.lf 28139120 34303431)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_69_p3 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18119490 18119490) (.lf 18353563 22332915)) (.spT (.lf 18078606 18078606) (.lf 18317855 22279354))) (.lf 28056762 34172543)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_69_p4 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18038035 18038035) (.lf 18282094 22241780)) (.spT (.lf 17997776 17997776) (.lf 18246491 22188375))) (.lf 27974721 34064589)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_69_p5 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17957824 17957824) (.lf 18219771 22136424)) (.spT (.lf 17918175 17918175) (.lf 18193121 22092007))) (.lf 27920136 33962815)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_69_p6 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17878828 17878828) (.lf 18157657 22037200)) (.spT (.lf 17839778 17839778) (.lf 18131085 22001770))) (.lf 27838525 33855594)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_69_p7 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17801022 17801022) (.lf 18104513 21959963)) (.spT (.lf 17762558 17762558) (.lf 18069187 21906975))) (.lf 27757046 33726104)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_69_p8 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17724382 17724382) (.lf 18034800 21859587)) (.spT (.lf 17686491 17686491) (.lf 18008369 21815535))) (.lf 27690690 33624030)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_69_p9 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17648883 17648883) (.lf 17982046 21775911)) (.spT (.lf 17611553 17611553) (.lf 17946890 21723178))) (.lf 27623184 33520464)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_69_p10 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17574501 17574501) (.lf 17920609 21683628)) (.spT (.lf 17537721 17537721) (.lf 17894307 21639791))) (.lf 27555745 33417042)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_69_p11 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17501213 17501213) (.lf 17859430 21591679)) (.spT (.lf 17464972 17464972) (.lf 17841938 21556694))) (.lf 27488569 33313980)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_69_p12 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17428997 17428997) (.lf 17798292 21517060)) (.spT (.lf 17393284 17393284) (.lf 17763393 21464712))) (.lf 27421325 33210686)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_69_p13 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17357831 17357831) (.lf 17746199 21425601)) (.spT (.lf 17322636 17322636) (.lf 17720089 21390788))) (.lf 27354476 33108127)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_69_p14 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17287695 17287695) (.lf 17699618 21349266)) (.spT (.lf 17253006 17253006) (.lf 17665216 21297663))) (.lf 27389170 33008652)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_69_p15 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17218567 17218567) (.lf 17630748 21258293)) (.spT (.lf 17184374 17184374) (.lf 17613580 21223958))) (.lf 27335728 32931324)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_69 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18371586 18371586) (.lf 18552989 22636865)) (.spT (.lf 18328744 18328744) (.lf 18516788 22582563))) (.lf 28213204 34452196)) (.spT (.spC (.spT (.lf 18286237 18286237) (.lf 18497407 22525504)) (.spT (.lf 18244061 18244061) (.lf 18443531 22480607))) (.lf 28221747 34434754))) (.spC (.spT (.spC (.spT (.lf 18202214 18202214) (.lf 18407438 22429049)) (.spT (.lf 18160691 18160691) (.lf 18389532 22375331))) (.lf 28139120 34303431)) (.spT (.spC (.spT (.lf 18119490 18119490) (.lf 18353563 22332915)) (.spT (.lf 18078606 18078606) (.lf 18317855 22279354))) (.lf 28056762 34172543)))) (.spC (.spC (.spT (.spC (.spT (.lf 18038035 18038035) (.lf 18282094 22241780)) (.spT (.lf 17997776 17997776) (.lf 18246491 22188375))) (.lf 27974721 34064589)) (.spT (.spC (.spT (.lf 17957824 17957824) (.lf 18219771 22136424)) (.spT (.lf 17918175 17918175) (.lf 18193121 22092007))) (.lf 27920136 33962815))) (.spC (.spT (.spC (.spT (.lf 17878828 17878828) (.lf 18157657 22037200)) (.spT (.lf 17839778 17839778) (.lf 18131085 22001770))) (.lf 27838525 33855594)) (.spT (.spC (.spT (.lf 17801022 17801022) (.lf 18104513 21959963)) (.spT (.lf 17762558 17762558) (.lf 18069187 21906975))) (.lf 27757046 33726104))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17724382 17724382) (.lf 18034800 21859587)) (.spT (.lf 17686491 17686491) (.lf 18008369 21815535))) (.lf 27690690 33624030)) (.spT (.spC (.spT (.lf 17648883 17648883) (.lf 17982046 21775911)) (.spT (.lf 17611553 17611553) (.lf 17946890 21723178))) (.lf 27623184 33520464))) (.spC (.spT (.spC (.spT (.lf 17574501 17574501) (.lf 17920609 21683628)) (.spT (.lf 17537721 17537721) (.lf 17894307 21639791))) (.lf 27555745 33417042)) (.spT (.spC (.spT (.lf 17501213 17501213) (.lf 17859430 21591679)) (.spT (.lf 17464972 17464972) (.lf 17841938 21556694))) (.lf 27488569 33313980)))) (.spC (.spC (.spT (.spC (.spT (.lf 17428997 17428997) (.lf 17798292 21517060)) (.spT (.lf 17393284 17393284) (.lf 17763393 21464712))) (.lf 27421325 33210686)) (.spT (.spC (.spT (.lf 17357831 17357831) (.lf 17746199 21425601)) (.spT (.lf 17322636 17322636) (.lf 17720089 21390788))) (.lf 27354476 33108127))) (.spC (.spT (.spC (.spT (.lf 17287695 17287695) (.lf 17699618 21349266)) (.spT (.lf 17253006 17253006) (.lf 17665216 21297663))) (.lf 27389170 33008652)) (.spT (.spC (.spT (.lf 17218567 17218567) (.lf 17630748 21258293)) (.spT (.lf 17184374 17184374) (.lf 17613580 21223958))) (.lf 27335728 32931324)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩) (by decide +kernel) c4_B4_sub_69_p0 c4_B4_sub_69_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩) (by decide +kernel) c4_B4_sub_69_p2 c4_B4_sub_69_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) c4_B4_sub_69_p4 c4_B4_sub_69_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) c4_B4_sub_69_p6 c4_B4_sub_69_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) c4_B4_sub_69_p8 c4_B4_sub_69_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) c4_B4_sub_69_p10 c4_B4_sub_69_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) c4_B4_sub_69_p12 c4_B4_sub_69_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) c4_B4_sub_69_p14 c4_B4_sub_69_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 226265092 285167293) (.lf 226265092 285167293)) (.lf 268166035 337543471)) (.spT (.spC (.lf 217035668 274299486) (.lf 217035668 274299486)) (.lf 258423865 327801302))) (.spC (.spT (.spC (.lf 211043483 269151692) (.lf 211043483 269151692)) (.lf 250705948 320565997)) (.spT (.spC (.lf 204885067 262838844) (.lf 204885067 262838844)) (.lf 243956172 314298349)))) (.spC (.spC (.spT (.spC (.lf 203037566 258740434) (.lf 203037566 258740434)) (.lf 240637115 308559837)) (.spT (.spC (.lf 200918019 254583636) (.lf 200918019 254583636)) (.lf 239232618 304112264))) (.spC (.spT (.spC (.lf 200135663 252213195) (.lf 200135663 252213195)) (.lf 238301069 300618100)) (.spT (.spC (.lf 199745155 249517778) (.lf 199745155 249517778)) (.lf 237836091 297828234))))) = true) ∧
    (evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 427125080 547057831) (.spT (.lf 380212752 486980332) (.lf 420451251 538715545))) (.spC (.lf 585319555 763586518) (.lf 585319555 763586518))) (.spT (.spC (.lf 401707950 519798608) (.lf 401707950 519798608)) (.lf 554917494 725323605))) (.spC (.spT (.spC (.lf 389555396 505268570) (.lf 389555396 505268570)) (.lf 533835173 705456760)) (.spT (.spC (.lf 387660672 494075659) (.lf 387660672 494075659)) (.lf 459449685 590990827)))) = true) ∧
    (evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 737813464 983745512) (.lf 814138994 1095053578)) (.spT (.lf 708017151 934849469) (.lf 781260304 1035558805))) (.spC (.lf 1081075463 1487156017) (.lf 1081075463 1487156017))) (.spT (.spC (.lf 740512639 995416255) (.spT (.lf 672400301 885304321) (.lf 741958953 983845745))) (.spC (.lf 1011348280 1393098968) (.lf 1011348280 1393098968)))) = true) ∧
    (evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1344722242 1914032835) (.lf 1344722242 1914032835)) (.lf 1597575996 2350780230)) (.spT (.lf 1282147322 1786681206) (.lf 1414783252 1974582106))) (.spC (.spT (.lf 1818619866 2770124663) (.spC (.lf 2065313812 3321833019) (.lf 2037457942 3196481603))) (.lf 1887231698 2728911127))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18371586 18371586) (.lf 18552989 22636865)) (.spT (.lf 18328744 18328744) (.lf 18516788 22582563))) (.lf 28213204 34452196)) (.spT (.spC (.spT (.lf 18286237 18286237) (.lf 18497407 22525504)) (.spT (.lf 18244061 18244061) (.lf 18443531 22480607))) (.lf 28221747 34434754))) (.spC (.spT (.spC (.spT (.lf 18202214 18202214) (.lf 18407438 22429049)) (.spT (.lf 18160691 18160691) (.lf 18389532 22375331))) (.lf 28139120 34303431)) (.spT (.spC (.spT (.lf 18119490 18119490) (.lf 18353563 22332915)) (.spT (.lf 18078606 18078606) (.lf 18317855 22279354))) (.lf 28056762 34172543)))) (.spC (.spC (.spT (.spC (.spT (.lf 18038035 18038035) (.lf 18282094 22241780)) (.spT (.lf 17997776 17997776) (.lf 18246491 22188375))) (.lf 27974721 34064589)) (.spT (.spC (.spT (.lf 17957824 17957824) (.lf 18219771 22136424)) (.spT (.lf 17918175 17918175) (.lf 18193121 22092007))) (.lf 27920136 33962815))) (.spC (.spT (.spC (.spT (.lf 17878828 17878828) (.lf 18157657 22037200)) (.spT (.lf 17839778 17839778) (.lf 18131085 22001770))) (.lf 27838525 33855594)) (.spT (.spC (.spT (.lf 17801022 17801022) (.lf 18104513 21959963)) (.spT (.lf 17762558 17762558) (.lf 18069187 21906975))) (.lf 27757046 33726104))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17724382 17724382) (.lf 18034800 21859587)) (.spT (.lf 17686491 17686491) (.lf 18008369 21815535))) (.lf 27690690 33624030)) (.spT (.spC (.spT (.lf 17648883 17648883) (.lf 17982046 21775911)) (.spT (.lf 17611553 17611553) (.lf 17946890 21723178))) (.lf 27623184 33520464))) (.spC (.spT (.spC (.spT (.lf 17574501 17574501) (.lf 17920609 21683628)) (.spT (.lf 17537721 17537721) (.lf 17894307 21639791))) (.lf 27555745 33417042)) (.spT (.spC (.spT (.lf 17501213 17501213) (.lf 17859430 21591679)) (.spT (.lf 17464972 17464972) (.lf 17841938 21556694))) (.lf 27488569 33313980)))) (.spC (.spC (.spT (.spC (.spT (.lf 17428997 17428997) (.lf 17798292 21517060)) (.spT (.lf 17393284 17393284) (.lf 17763393 21464712))) (.lf 27421325 33210686)) (.spT (.spC (.spT (.lf 17357831 17357831) (.lf 17746199 21425601)) (.spT (.lf 17322636 17322636) (.lf 17720089 21390788))) (.lf 27354476 33108127))) (.spC (.spT (.spC (.spT (.lf 17287695 17287695) (.lf 17699618 21349266)) (.spT (.lf 17253006 17253006) (.lf 17665216 21297663))) (.lf 27389170 33008652)) (.spT (.spC (.spT (.lf 17218567 17218567) (.lf 17630748 21258293)) (.spT (.lf 17184374 17184374) (.lf 17613580 21223958))) (.lf 27335728 32931324)))))) = true) :=
  ⟨c4_B4_sub_64, c4_B4_sub_65, c4_B4_sub_66, c4_B4_sub_67, c4_B4_bot_s1_1, c4_B4_sub_69⟩
