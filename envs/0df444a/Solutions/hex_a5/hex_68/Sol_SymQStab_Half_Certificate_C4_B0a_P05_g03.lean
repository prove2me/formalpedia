-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P05_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:11:45.618794+00:00
-- url     : https://prove2.me/submissions/d41e064a-c215-4bc4-8562-756df27ee4b7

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

private theorem c4_B0a_sub_88_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56846556 56846556) (.lf 61685807 62420893)) (.spT (.lf 56857458 56857458) (.lf 61715897 62450984))) (.lf 82949826 82949826)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_88_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56869568 56869568) (.lf 61746106 62455944)) (.spT (.lf 56882846 56882846) (.lf 61746106 62455944))) (.lf 83077428 83077428)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_88_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56897253 56897253) (.lf 61806449 62510830)) (.spT (.lf 56912753 56912753) (.lf 61806449 62540994))) (.lf 83208776 83208776)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_88_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56929311 56929311) (.lf 61836642 62545861)) (.spT (.lf 56946894 56946894) (.lf 61866836 62576055))) (.lf 83343607 83343607)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_88_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56965467 56965467) (.lf 61896883 62600580)) (.spT (.lf 56985002 56985002) (.lf 61927121 62630818))) (.lf 83481677 83481677)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_88_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57005467 57005467) (.lf 61957358 62660685)) (.spT (.lf 57026834 57026834) (.lf 61987641 62690968))) (.lf 83622767 83622767)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_88_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57049075 57049075) (.lf 62048072 62750994)) (.spT (.lf 57072164 57072164) (.lf 62078399 62781321))) (.spC (.lf 83378836 84335033) (.lf 83378836 84335033))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_88_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57096076 57096076) (.lf 62108681 62811231)) (.spT (.lf 57120785 57120785) (.lf 62139052 62841602))) (.spC (.lf 83501093 84457290) (.lf 83501093 84457290))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_88_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57146268 57146268) (.lf 62169684 62871825)) (.spT (.lf 57172503 57172503) (.lf 62230515 62902241))) (.spC (.lf 83624000 84580161) (.lf 83624000 84580161))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_88_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57199467 57199467) (.lf 62230381 62932150)) (.spT (.lf 57227139 57227139) (.lf 62291302 62993071))) (.lf 83461763 84702776)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_88_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57255499 57255499) (.lf 62331578 63032744)) (.spT (.lf 57284528 57284528) (.lf 62362028 63063195))) (.spC (.lf 83910463 84866589) (.lf 83910463 84866589))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_88_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57314206 57314206) (.lf 62401784 63093296)) (.spT (.lf 57344515 57344515) (.lf 62432209 63123721))) (.spC (.lf 84483278 84483278) (.lf 84033439 85275393))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_88_p12 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57375438 57375438) (.lf 62462814 63179153)) (.spT (.lf 57406957 57406957) (.lf 62523783 63209638))) (.spC (.lf 84640134 84640134) (.lf 84197728 85404617))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_88_p13 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57439056 57439056) (.lf 62575478 63245007)) (.spT (.lf 57471720 57471720) (.lf 62606077 63306205))) (.spC (.lf 84798784 84798784) (.lf 84238841 85481983))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_88_p14 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57504933 57504933) (.lf 62645989 63345707)) (.spT (.lf 57538680 57538680) (.lf 68539161 68539161))) (.spC (.lf 84320944 85564542) (.lf 84403410 85647007))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_88_p15 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57572947 57572947) (.lf 68592180 68592180)) (.spT (.lf 57607721 57607721) (.lf 68645652 68645652))) (.spC (.spT (.lf 79611413 79611413) (.lf 84527108 85735328)) (.spT (.lf 79683583 79683583) (.lf 84568421 85817955)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_88 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56846556 56846556) (.lf 61685807 62420893)) (.spT (.lf 56857458 56857458) (.lf 61715897 62450984))) (.lf 82949826 82949826)) (.spT (.spC (.spT (.lf 56869568 56869568) (.lf 61746106 62455944)) (.spT (.lf 56882846 56882846) (.lf 61746106 62455944))) (.lf 83077428 83077428))) (.spC (.spT (.spC (.spT (.lf 56897253 56897253) (.lf 61806449 62510830)) (.spT (.lf 56912753 56912753) (.lf 61806449 62540994))) (.lf 83208776 83208776)) (.spT (.spC (.spT (.lf 56929311 56929311) (.lf 61836642 62545861)) (.spT (.lf 56946894 56946894) (.lf 61866836 62576055))) (.lf 83343607 83343607)))) (.spC (.spC (.spT (.spC (.spT (.lf 56965467 56965467) (.lf 61896883 62600580)) (.spT (.lf 56985002 56985002) (.lf 61927121 62630818))) (.lf 83481677 83481677)) (.spT (.spC (.spT (.lf 57005467 57005467) (.lf 61957358 62660685)) (.spT (.lf 57026834 57026834) (.lf 61987641 62690968))) (.lf 83622767 83622767))) (.spC (.spT (.spC (.spT (.lf 57049075 57049075) (.lf 62048072 62750994)) (.spT (.lf 57072164 57072164) (.lf 62078399 62781321))) (.spC (.lf 83378836 84335033) (.lf 83378836 84335033))) (.spT (.spC (.spT (.lf 57096076 57096076) (.lf 62108681 62811231)) (.spT (.lf 57120785 57120785) (.lf 62139052 62841602))) (.spC (.lf 83501093 84457290) (.lf 83501093 84457290)))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57146268 57146268) (.lf 62169684 62871825)) (.spT (.lf 57172503 57172503) (.lf 62230515 62902241))) (.spC (.lf 83624000 84580161) (.lf 83624000 84580161))) (.spT (.spC (.spT (.lf 57199467 57199467) (.lf 62230381 62932150)) (.spT (.lf 57227139 57227139) (.lf 62291302 62993071))) (.lf 83461763 84702776))) (.spC (.spT (.spC (.spT (.lf 57255499 57255499) (.lf 62331578 63032744)) (.spT (.lf 57284528 57284528) (.lf 62362028 63063195))) (.spC (.lf 83910463 84866589) (.lf 83910463 84866589))) (.spT (.spC (.spT (.lf 57314206 57314206) (.lf 62401784 63093296)) (.spT (.lf 57344515 57344515) (.lf 62432209 63123721))) (.spC (.lf 84483278 84483278) (.lf 84033439 85275393))))) (.spC (.spC (.spT (.spC (.spT (.lf 57375438 57375438) (.lf 62462814 63179153)) (.spT (.lf 57406957 57406957) (.lf 62523783 63209638))) (.spC (.lf 84640134 84640134) (.lf 84197728 85404617))) (.spT (.spC (.spT (.lf 57439056 57439056) (.lf 62575478 63245007)) (.spT (.lf 57471720 57471720) (.lf 62606077 63306205))) (.spC (.lf 84798784 84798784) (.lf 84238841 85481983)))) (.spC (.spT (.spC (.spT (.lf 57504933 57504933) (.lf 62645989 63345707)) (.spT (.lf 57538680 57538680) (.lf 68539161 68539161))) (.spC (.lf 84320944 85564542) (.lf 84403410 85647007))) (.spT (.spC (.spT (.lf 57572947 57572947) (.lf 68592180 68592180)) (.spT (.lf 57607721 57607721) (.lf 68645652 68645652))) (.spC (.spT (.lf 79611413 79611413) (.lf 84527108 85735328)) (.spT (.lf 79683583 79683583) (.lf 84568421 85817955)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) c4_B0a_sub_88_p0 c4_B0a_sub_88_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) c4_B0a_sub_88_p2 c4_B0a_sub_88_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) c4_B0a_sub_88_p4 c4_B0a_sub_88_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) c4_B0a_sub_88_p6 c4_B0a_sub_88_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) c4_B0a_sub_88_p8 c4_B0a_sub_88_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) c4_B0a_sub_88_p10 c4_B0a_sub_88_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) c4_B0a_sub_88_p12 c4_B0a_sub_88_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) c4_B0a_sub_88_p14 c4_B0a_sub_88_p15))))

private theorem c4_B0a_sub_89_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101209570 101209570) (.lf 109697889 112237087)) (.spT (.lf 101306699 101306699) (.lf 109804963 112344162))) (.spC (.lf 147868988 152366472) (.lf 147868988 152366472))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_89_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101417072 101417072) (.lf 109965994 112501465)) (.spT (.lf 101539382 101539382) (.lf 110180981 112662706))) (.spC (.lf 148447731 152949152) (.lf 148447731 152949152))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_89_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101672475 101672475) (.lf 110358105 112863690)) (.spT (.lf 101815327 101815327) (.lf 110519762 113025348))) (.spC (.lf 149173714 153616834) (.lf 149173714 153616834))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_89_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101967030 101967030) (.lf 110735938 113209061)) (.spT (.lf 102126774 102126774) (.lf 110898228 113371351))) (.spC (.lf 149757564 154522894) (.lf 149757564 154522894))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_89_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102293836 102293836) (.lf 111129668 113641615)) (.spT (.lf 102467569 102467569) (.lf 111400848 113804323))) (.spC (.lf 151001164 155452112) (.lf 151001164 155452112))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_89_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102647390 102647390) (.lf 111618854 114071822)) (.spT (.lf 102832778 102832778) (.lf 111836860 114344329))) (.spC (.lf 151739917 156195874) (.lf 151739917 156195874))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_89_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103023260 103023260) (.lf 112055087 114504046)) (.spT (.lf 103218412 103218412) (.lf 112274158 114777885))) (.spC (.lf 152184044 156645786) (.lf 152481860 156943602))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_89_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103417847 103417847) (.lf 124128655 124128655)) (.spT (.lf 103621217 103621217) (.lf 124416176 124416176))) (.spC (.spT (.lf 144839463 144839463) (.lf 152929313 157470937)) (.lf 153228588 157695393))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_89 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 101209570 101209570) (.lf 109697889 112237087)) (.spT (.lf 101306699 101306699) (.lf 109804963 112344162))) (.spC (.lf 147868988 152366472) (.lf 147868988 152366472))) (.spT (.spC (.spT (.lf 101417072 101417072) (.lf 109965994 112501465)) (.spT (.lf 101539382 101539382) (.lf 110180981 112662706))) (.spC (.lf 148447731 152949152) (.lf 148447731 152949152)))) (.spC (.spT (.spC (.spT (.lf 101672475 101672475) (.lf 110358105 112863690)) (.spT (.lf 101815327 101815327) (.lf 110519762 113025348))) (.spC (.lf 149173714 153616834) (.lf 149173714 153616834))) (.spT (.spC (.spT (.lf 101967030 101967030) (.lf 110735938 113209061)) (.spT (.lf 102126774 102126774) (.lf 110898228 113371351))) (.spC (.lf 149757564 154522894) (.lf 149757564 154522894))))) (.spC (.spC (.spT (.spC (.spT (.lf 102293836 102293836) (.lf 111129668 113641615)) (.spT (.lf 102467569 102467569) (.lf 111400848 113804323))) (.spC (.lf 151001164 155452112) (.lf 151001164 155452112))) (.spT (.spC (.spT (.lf 102647390 102647390) (.lf 111618854 114071822)) (.spT (.lf 102832778 102832778) (.lf 111836860 114344329))) (.spC (.lf 151739917 156195874) (.lf 151739917 156195874)))) (.spC (.spT (.spC (.spT (.lf 103023260 103023260) (.lf 112055087 114504046)) (.spT (.lf 103218412 103218412) (.lf 112274158 114777885))) (.spC (.lf 152184044 156645786) (.lf 152481860 156943602))) (.spT (.spC (.spT (.lf 103417847 103417847) (.lf 124128655 124128655)) (.spT (.lf 103621217 103621217) (.lf 124416176 124416176))) (.spC (.spT (.lf 144839463 144839463) (.lf 152929313 157470937)) (.lf 153228588 157695393)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B0a_sub_89_p0 c4_B0a_sub_89_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B0a_sub_89_p2 c4_B0a_sub_89_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) c4_B0a_sub_89_p4 c4_B0a_sub_89_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) c4_B0a_sub_89_p6 c4_B0a_sub_89_p7)))

private theorem c4_B0a_sub_90_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103828204 103828204) (.lf 124706582 124706582)) (.spT (.lf 104038520 104038520) (.lf 124999612 124999612))) (.spC (.spT (.lf 145584960 145584960) (.lf 153829693 158300837)) (.spT (.lf 145960704 145960704) (.lf 154130435 158751951)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_90_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104251902 104251902) (.lf 125295028 125295028)) (.spT (.lf 104468111 104468111) (.lf 125592615 125592615))) (.spC (.spT (.lf 146338154 146338154) (.lf 154582284 159134089)) (.spT (.lf 146717119 146717119) (.lf 155035605 159587410)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_90_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104686926 104686926) (.lf 125892175 125892175)) (.spT (.lf 104908149 104908149) (.lf 126193531 126193531))) (.spC (.spT (.lf 147097424 147097424) (.lf 155490269 159992518)) (.spT (.lf 147478913 147478913) (.lf 155946252 160448501)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_90_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105131595 105131595) (.lf 126496520 126496520)) (.spT (.lf 105357096 105357096) (.lf 126800992 126800992))) (.spC (.spT (.lf 147861444 147861444) (.lf 156321777 160808320)) (.spT (.lf 148244887 148244887) (.lf 156704543 161267640)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_90_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105584499 105584499) (.lf 127106812 127106812)) (.spT (.lf 105813659 105813659) (.lf 127413857 127413857))) (.spC (.spT (.lf 148629126 148629126) (.lf 157166467 161669997)) (.spT (.lf 149014054 149014054) (.lf 157473433 162053705)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_90_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106044448 106044448) (.lf 127722012 127722012)) (.spT (.lf 106276745 106276745) (.lf 128031173 128031173))) (.spC (.spT (.lf 149399575 149399575) (.lf 158006487 162505216)) (.spT (.lf 149785601 149785601) (.lf 158393379 162892107)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_90_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106510440 106510440) (.lf 128341247 128341247)) (.spT (.lf 106745429 106745429) (.lf 128652145 128652145))) (.spC (.spT (.lf 150172054 150172054) (.lf 158823031 163328448)) (.spT (.lf 150558860 150558860) (.lf 159288788 163794205)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_90_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106981619 106981619) (.lf 128963787 128963787)) (.spT (.lf 107218922 107218922) (.lf 129276100 129276100))) (.spC (.spT (.lf 150945955 150945955) (.lf 159714588 164225275)) (.spT (.lf 151333278 151333278) (.lf 160105280 164615966)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_90 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 103828204 103828204) (.lf 124706582 124706582)) (.spT (.lf 104038520 104038520) (.lf 124999612 124999612))) (.spC (.spT (.lf 145584960 145584960) (.lf 153829693 158300837)) (.spT (.lf 145960704 145960704) (.lf 154130435 158751951)))) (.spT (.spC (.spT (.lf 104251902 104251902) (.lf 125295028 125295028)) (.spT (.lf 104468111 104468111) (.lf 125592615 125592615))) (.spC (.spT (.lf 146338154 146338154) (.lf 154582284 159134089)) (.spT (.lf 146717119 146717119) (.lf 155035605 159587410))))) (.spC (.spT (.spC (.spT (.lf 104686926 104686926) (.lf 125892175 125892175)) (.spT (.lf 104908149 104908149) (.lf 126193531 126193531))) (.spC (.spT (.lf 147097424 147097424) (.lf 155490269 159992518)) (.spT (.lf 147478913 147478913) (.lf 155946252 160448501)))) (.spT (.spC (.spT (.lf 105131595 105131595) (.lf 126496520 126496520)) (.spT (.lf 105357096 105357096) (.lf 126800992 126800992))) (.spC (.spT (.lf 147861444 147861444) (.lf 156321777 160808320)) (.spT (.lf 148244887 148244887) (.lf 156704543 161267640)))))) (.spC (.spC (.spT (.spC (.spT (.lf 105584499 105584499) (.lf 127106812 127106812)) (.spT (.lf 105813659 105813659) (.lf 127413857 127413857))) (.spC (.spT (.lf 148629126 148629126) (.lf 157166467 161669997)) (.spT (.lf 149014054 149014054) (.lf 157473433 162053705)))) (.spT (.spC (.spT (.lf 106044448 106044448) (.lf 127722012 127722012)) (.spT (.lf 106276745 106276745) (.lf 128031173 128031173))) (.spC (.spT (.lf 149399575 149399575) (.lf 158006487 162505216)) (.spT (.lf 149785601 149785601) (.lf 158393379 162892107))))) (.spC (.spT (.spC (.spT (.lf 106510440 106510440) (.lf 128341247 128341247)) (.spT (.lf 106745429 106745429) (.lf 128652145 128652145))) (.spC (.spT (.lf 150172054 150172054) (.lf 158823031 163328448)) (.spT (.lf 150558860 150558860) (.lf 159288788 163794205)))) (.spT (.spC (.spT (.lf 106981619 106981619) (.lf 128963787 128963787)) (.spT (.lf 107218922 107218922) (.lf 129276100 129276100))) (.spC (.spT (.lf 150945955 150945955) (.lf 159714588 164225275)) (.spT (.lf 151333278 151333278) (.lf 160105280 164615966))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) c4_B0a_sub_90_p0 c4_B0a_sub_90_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) c4_B0a_sub_90_p2 c4_B0a_sub_90_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) c4_B0a_sub_90_p4 c4_B0a_sub_90_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) c4_B0a_sub_90_p6 c4_B0a_sub_90_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56846556 56846556) (.lf 61685807 62420893)) (.spT (.lf 56857458 56857458) (.lf 61715897 62450984))) (.lf 82949826 82949826)) (.spT (.spC (.spT (.lf 56869568 56869568) (.lf 61746106 62455944)) (.spT (.lf 56882846 56882846) (.lf 61746106 62455944))) (.lf 83077428 83077428))) (.spC (.spT (.spC (.spT (.lf 56897253 56897253) (.lf 61806449 62510830)) (.spT (.lf 56912753 56912753) (.lf 61806449 62540994))) (.lf 83208776 83208776)) (.spT (.spC (.spT (.lf 56929311 56929311) (.lf 61836642 62545861)) (.spT (.lf 56946894 56946894) (.lf 61866836 62576055))) (.lf 83343607 83343607)))) (.spC (.spC (.spT (.spC (.spT (.lf 56965467 56965467) (.lf 61896883 62600580)) (.spT (.lf 56985002 56985002) (.lf 61927121 62630818))) (.lf 83481677 83481677)) (.spT (.spC (.spT (.lf 57005467 57005467) (.lf 61957358 62660685)) (.spT (.lf 57026834 57026834) (.lf 61987641 62690968))) (.lf 83622767 83622767))) (.spC (.spT (.spC (.spT (.lf 57049075 57049075) (.lf 62048072 62750994)) (.spT (.lf 57072164 57072164) (.lf 62078399 62781321))) (.spC (.lf 83378836 84335033) (.lf 83378836 84335033))) (.spT (.spC (.spT (.lf 57096076 57096076) (.lf 62108681 62811231)) (.spT (.lf 57120785 57120785) (.lf 62139052 62841602))) (.spC (.lf 83501093 84457290) (.lf 83501093 84457290)))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57146268 57146268) (.lf 62169684 62871825)) (.spT (.lf 57172503 57172503) (.lf 62230515 62902241))) (.spC (.lf 83624000 84580161) (.lf 83624000 84580161))) (.spT (.spC (.spT (.lf 57199467 57199467) (.lf 62230381 62932150)) (.spT (.lf 57227139 57227139) (.lf 62291302 62993071))) (.lf 83461763 84702776))) (.spC (.spT (.spC (.spT (.lf 57255499 57255499) (.lf 62331578 63032744)) (.spT (.lf 57284528 57284528) (.lf 62362028 63063195))) (.spC (.lf 83910463 84866589) (.lf 83910463 84866589))) (.spT (.spC (.spT (.lf 57314206 57314206) (.lf 62401784 63093296)) (.spT (.lf 57344515 57344515) (.lf 62432209 63123721))) (.spC (.lf 84483278 84483278) (.lf 84033439 85275393))))) (.spC (.spC (.spT (.spC (.spT (.lf 57375438 57375438) (.lf 62462814 63179153)) (.spT (.lf 57406957 57406957) (.lf 62523783 63209638))) (.spC (.lf 84640134 84640134) (.lf 84197728 85404617))) (.spT (.spC (.spT (.lf 57439056 57439056) (.lf 62575478 63245007)) (.spT (.lf 57471720 57471720) (.lf 62606077 63306205))) (.spC (.lf 84798784 84798784) (.lf 84238841 85481983)))) (.spC (.spT (.spC (.spT (.lf 57504933 57504933) (.lf 62645989 63345707)) (.spT (.lf 57538680 57538680) (.lf 68539161 68539161))) (.spC (.lf 84320944 85564542) (.lf 84403410 85647007))) (.spT (.spC (.spT (.lf 57572947 57572947) (.lf 68592180 68592180)) (.spT (.lf 57607721 57607721) (.lf 68645652 68645652))) (.spC (.spT (.lf 79611413 79611413) (.lf 84527108 85735328)) (.spT (.lf 79683583 79683583) (.lf 84568421 85817955)))))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 101209570 101209570) (.lf 109697889 112237087)) (.spT (.lf 101306699 101306699) (.lf 109804963 112344162))) (.spC (.lf 147868988 152366472) (.lf 147868988 152366472))) (.spT (.spC (.spT (.lf 101417072 101417072) (.lf 109965994 112501465)) (.spT (.lf 101539382 101539382) (.lf 110180981 112662706))) (.spC (.lf 148447731 152949152) (.lf 148447731 152949152)))) (.spC (.spT (.spC (.spT (.lf 101672475 101672475) (.lf 110358105 112863690)) (.spT (.lf 101815327 101815327) (.lf 110519762 113025348))) (.spC (.lf 149173714 153616834) (.lf 149173714 153616834))) (.spT (.spC (.spT (.lf 101967030 101967030) (.lf 110735938 113209061)) (.spT (.lf 102126774 102126774) (.lf 110898228 113371351))) (.spC (.lf 149757564 154522894) (.lf 149757564 154522894))))) (.spC (.spC (.spT (.spC (.spT (.lf 102293836 102293836) (.lf 111129668 113641615)) (.spT (.lf 102467569 102467569) (.lf 111400848 113804323))) (.spC (.lf 151001164 155452112) (.lf 151001164 155452112))) (.spT (.spC (.spT (.lf 102647390 102647390) (.lf 111618854 114071822)) (.spT (.lf 102832778 102832778) (.lf 111836860 114344329))) (.spC (.lf 151739917 156195874) (.lf 151739917 156195874)))) (.spC (.spT (.spC (.spT (.lf 103023260 103023260) (.lf 112055087 114504046)) (.spT (.lf 103218412 103218412) (.lf 112274158 114777885))) (.spC (.lf 152184044 156645786) (.lf 152481860 156943602))) (.spT (.spC (.spT (.lf 103417847 103417847) (.lf 124128655 124128655)) (.spT (.lf 103621217 103621217) (.lf 124416176 124416176))) (.spC (.spT (.lf 144839463 144839463) (.lf 152929313 157470937)) (.lf 153228588 157695393)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 103828204 103828204) (.lf 124706582 124706582)) (.spT (.lf 104038520 104038520) (.lf 124999612 124999612))) (.spC (.spT (.lf 145584960 145584960) (.lf 153829693 158300837)) (.spT (.lf 145960704 145960704) (.lf 154130435 158751951)))) (.spT (.spC (.spT (.lf 104251902 104251902) (.lf 125295028 125295028)) (.spT (.lf 104468111 104468111) (.lf 125592615 125592615))) (.spC (.spT (.lf 146338154 146338154) (.lf 154582284 159134089)) (.spT (.lf 146717119 146717119) (.lf 155035605 159587410))))) (.spC (.spT (.spC (.spT (.lf 104686926 104686926) (.lf 125892175 125892175)) (.spT (.lf 104908149 104908149) (.lf 126193531 126193531))) (.spC (.spT (.lf 147097424 147097424) (.lf 155490269 159992518)) (.spT (.lf 147478913 147478913) (.lf 155946252 160448501)))) (.spT (.spC (.spT (.lf 105131595 105131595) (.lf 126496520 126496520)) (.spT (.lf 105357096 105357096) (.lf 126800992 126800992))) (.spC (.spT (.lf 147861444 147861444) (.lf 156321777 160808320)) (.spT (.lf 148244887 148244887) (.lf 156704543 161267640)))))) (.spC (.spC (.spT (.spC (.spT (.lf 105584499 105584499) (.lf 127106812 127106812)) (.spT (.lf 105813659 105813659) (.lf 127413857 127413857))) (.spC (.spT (.lf 148629126 148629126) (.lf 157166467 161669997)) (.spT (.lf 149014054 149014054) (.lf 157473433 162053705)))) (.spT (.spC (.spT (.lf 106044448 106044448) (.lf 127722012 127722012)) (.spT (.lf 106276745 106276745) (.lf 128031173 128031173))) (.spC (.spT (.lf 149399575 149399575) (.lf 158006487 162505216)) (.spT (.lf 149785601 149785601) (.lf 158393379 162892107))))) (.spC (.spT (.spC (.spT (.lf 106510440 106510440) (.lf 128341247 128341247)) (.spT (.lf 106745429 106745429) (.lf 128652145 128652145))) (.spC (.spT (.lf 150172054 150172054) (.lf 158823031 163328448)) (.spT (.lf 150558860 150558860) (.lf 159288788 163794205)))) (.spT (.spC (.spT (.lf 106981619 106981619) (.lf 128963787 128963787)) (.spT (.lf 107218922 107218922) (.lf 129276100 129276100))) (.spC (.spT (.lf 150945955 150945955) (.lf 159714588 164225275)) (.spT (.lf 151333278 151333278) (.lf 160105280 164615966))))))) = true) :=
  ⟨c4_B0a_sub_88, c4_B0a_sub_89, c4_B0a_sub_90⟩
