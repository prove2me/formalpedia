-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P03_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:32:22.147531+00:00
-- url     : https://prove2.me/submissions/f127948a-ff08-46c9-bae3-a6ecab5511d4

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

private theorem c4_B1a_sub_59_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11165977 11165977) (.lf 12147904 12842932)) (.spT (.lf 11146850 11146850) (.lf 12136041 12825137))) (.lf 17859521 17859521)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_59_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11127816 11127816) (.lf 12118145 12807650)) (.spT (.lf 11108875 11108875) (.lf 12100393 12789898))) (.lf 17827983 17827983)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_59_p2 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23222017 23222017) (.lf 25137297 26644771)) (.spT (.lf 23195701 23195701) (.lf 25112821 26608056))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_59_p3 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11090026 11090026) (.lf 12078134 12766185)) (.spT (.lf 11071267 11071267) (.lf 12060415 12754372))) (.lf 17796799 17796799)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_59_p4 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11052599 11052599) (.lf 12048649 12731107)) (.spT (.lf 11034021 11034021) (.lf 12025071 12707528))) (.lf 17765966 17765966)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_59_p5 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23169731 23169731) (.lf 25092661 26582737)) (.spT (.lf 23144100 23144100) (.lf 25068168 26558244))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_59_p6 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11015532 11015532) (.lf 12008428 12691628)) (.spT (.lf 10997132 10997132) (.lf 11996690 12674020))) (.lf 17735478 17735478)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_59_p7 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10978820 10978820) (.lf 11973992 12657497)) (.spT (.lf 10960595 10960595) (.lf 11962310 12639974))) (.lf 17705331 17705331)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_59_p8 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23118804 23118804) (.lf 25045814 26529843)) (.spT (.lf 23093838 23093838) (.lf 25033585 26517614))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_59_p9 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10942456 10942456) (.lf 11945623 12625724)) (.spT (.lf 10924404 10924404) (.lf 11928142 12602415))) (.lf 17675518 17675518)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_59_p10 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10906437 10906437) (.lf 11910706 12584027)) (.spT (.lf 10888555 10888555) (.lf 11899074 12566579))) (.lf 17646036 17646036)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_59_p11 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23069197 23069197) (.lf 25009126 26492335)) (.spT (.lf 23044877 23044877) (.lf 24984727 26467936))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_59 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11165977 11165977) (.lf 12147904 12842932)) (.spT (.lf 11146850 11146850) (.lf 12136041 12825137))) (.lf 17859521 17859521)) (.spT (.spC (.spT (.lf 11127816 11127816) (.lf 12118145 12807650)) (.spT (.lf 11108875 11108875) (.lf 12100393 12789898))) (.lf 17827983 17827983))) (.spC (.spT (.lf 23222017 23222017) (.lf 25137297 26644771)) (.spT (.lf 23195701 23195701) (.lf 25112821 26608056)))) (.spT (.spC (.spT (.spC (.spT (.lf 11090026 11090026) (.lf 12078134 12766185)) (.spT (.lf 11071267 11071267) (.lf 12060415 12754372))) (.lf 17796799 17796799)) (.spT (.spC (.spT (.lf 11052599 11052599) (.lf 12048649 12731107)) (.spT (.lf 11034021 11034021) (.lf 12025071 12707528))) (.lf 17765966 17765966))) (.spC (.spT (.lf 23169731 23169731) (.lf 25092661 26582737)) (.spT (.lf 23144100 23144100) (.lf 25068168 26558244))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11015532 11015532) (.lf 12008428 12691628)) (.spT (.lf 10997132 10997132) (.lf 11996690 12674020))) (.lf 17735478 17735478)) (.spT (.spC (.spT (.lf 10978820 10978820) (.lf 11973992 12657497)) (.spT (.lf 10960595 10960595) (.lf 11962310 12639974))) (.lf 17705331 17705331))) (.spC (.spT (.lf 23118804 23118804) (.lf 25045814 26529843)) (.spT (.lf 23093838 23093838) (.lf 25033585 26517614)))) (.spT (.spC (.spT (.spC (.spT (.lf 10942456 10942456) (.lf 11945623 12625724)) (.spT (.lf 10924404 10924404) (.lf 11928142 12602415))) (.lf 17675518 17675518)) (.spT (.spC (.spT (.lf 10906437 10906437) (.lf 11910706 12584027)) (.spT (.lf 10888555 10888555) (.lf 11899074 12566579))) (.lf 17646036 17646036))) (.spC (.spT (.lf 23069197 23069197) (.lf 25009126 26492335)) (.spT (.lf 23044877 23044877) (.lf 24984727 26467936)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩) (by decide +kernel) c4_B1a_sub_59_p0 c4_B1a_sub_59_p1) c4_B1a_sub_59_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩) (by decide +kernel) c4_B1a_sub_59_p3 c4_B1a_sub_59_p4) c4_B1a_sub_59_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩) (by decide +kernel) c4_B1a_sub_59_p6 c4_B1a_sub_59_p7) c4_B1a_sub_59_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩) (by decide +kernel) c4_B1a_sub_59_p9 c4_B1a_sub_59_p10) c4_B1a_sub_59_p11)))

private theorem c4_B1a_sub_60_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10870758 10870758) (.lf 11876854 12546685)) (.spT (.lf 10853044 10853044) (.lf 11859482 12529312))) (.lf 17616880 17616880)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_60_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10835413 10835413) (.lf 11847889 12512887)) (.spT (.lf 10817864 10817864) (.lf 11830551 12495549))) (.lf 17588046 17588046)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_60_p2 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23020873 23020873) (.lf 24963002 26435713)) (.spT (.lf 22997179 22997179) (.lf 24963002 26423524))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_60_p3 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10800398 10800398) (.lf 11808059 12474837)) (.spT (.lf 10783013 10783013) (.lf 11796550 12463329))) (.lf 17559527 17559527)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_60_p4 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10765708 10765708) (.lf 11779202 12443069)) (.spT (.lf 10748484 10748484) (.lf 11767722 12425848))) (.lf 17531321 17531321)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_60_p5 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22973793 22973793) (.lf 24926436 26390660)) (.spT (.lf 22950709 22950709) (.lf 24914276 26378501))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_60_p6 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10731340 10731340) (.lf 11750937 12405619)) (.spT (.lf 10714275 10714275) (.lf 11733741 12388422))) (.lf 17503423 17503423)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_60_p7 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10697288 10697288) (.lf 11716614 12372254)) (.spT (.lf 10680379 10680379) (.lf 11699460 12355099))) (.lf 17475828 17475828)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_60_p8 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22927924 22927924) (.lf 24893687 26355857)) (.spT (.lf 22905432 22905432) (.lf 24869353 26331523))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_60_p9 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10663548 10663548) (.lf 11688393 12341979)) (.spT (.lf 10646794 10646794) (.lf 11671304 12324891))) (.lf 17448533 17448533)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_60_p10 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10630117 10630117) (.lf 11653803 12308231)) (.spT (.lf 10613515 10613515) (.lf 11636707 12291135))) (.lf 17421533 17421533)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_60_p11 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22883230 22883230) (.lf 24860681 26309952)) (.spT (.lf 22861315 22861315) (.lf 24836332 26285602))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_60 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10870758 10870758) (.lf 11876854 12546685)) (.spT (.lf 10853044 10853044) (.lf 11859482 12529312))) (.lf 17616880 17616880)) (.spT (.spC (.spT (.lf 10835413 10835413) (.lf 11847889 12512887)) (.spT (.lf 10817864 10817864) (.lf 11830551 12495549))) (.lf 17588046 17588046))) (.spC (.spT (.lf 23020873 23020873) (.lf 24963002 26435713)) (.spT (.lf 22997179 22997179) (.lf 24963002 26423524)))) (.spT (.spC (.spT (.spC (.spT (.lf 10800398 10800398) (.lf 11808059 12474837)) (.spT (.lf 10783013 10783013) (.lf 11796550 12463329))) (.lf 17559527 17559527)) (.spT (.spC (.spT (.lf 10765708 10765708) (.lf 11779202 12443069)) (.spT (.lf 10748484 10748484) (.lf 11767722 12425848))) (.lf 17531321 17531321))) (.spC (.spT (.lf 22973793 22973793) (.lf 24926436 26390660)) (.spT (.lf 22950709 22950709) (.lf 24914276 26378501))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10731340 10731340) (.lf 11750937 12405619)) (.spT (.lf 10714275 10714275) (.lf 11733741 12388422))) (.lf 17503423 17503423)) (.spT (.spC (.spT (.lf 10697288 10697288) (.lf 11716614 12372254)) (.spT (.lf 10680379 10680379) (.lf 11699460 12355099))) (.lf 17475828 17475828))) (.spC (.spT (.lf 22927924 22927924) (.lf 24893687 26355857)) (.spT (.lf 22905432 22905432) (.lf 24869353 26331523)))) (.spT (.spC (.spT (.spC (.spT (.lf 10663548 10663548) (.lf 11688393 12341979)) (.spT (.lf 10646794 10646794) (.lf 11671304 12324891))) (.lf 17448533 17448533)) (.spT (.spC (.spT (.lf 10630117 10630117) (.lf 11653803 12308231)) (.spT (.lf 10613515 10613515) (.lf 11636707 12291135))) (.lf 17421533 17421533))) (.spC (.spT (.lf 22883230 22883230) (.lf 24860681 26309952)) (.spT (.lf 22861315 22861315) (.lf 24836332 26285602)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩) (by decide +kernel) c4_B1a_sub_60_p0 c4_B1a_sub_60_p1) c4_B1a_sub_60_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩) (by decide +kernel) c4_B1a_sub_60_p3 c4_B1a_sub_60_p4) c4_B1a_sub_60_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩) (by decide +kernel) c4_B1a_sub_60_p6 c4_B1a_sub_60_p7) c4_B1a_sub_60_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩) (by decide +kernel) c4_B1a_sub_60_p9 c4_B1a_sub_60_p10) c4_B1a_sub_60_p11)))

private theorem c4_B1a_sub_61_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10596989 10596989) (.lf 11625531 12275326)) (.spT (.lf 10580538 10580538) (.lf 11608476 12252587))) (.lf 17394825 17394825)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_61_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10564161 10564161) (.lf 11597261 12241674)) (.spT (.lf 10547859 10547859) (.lf 11574566 12218979))) (.lf 17368403 17368403)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_61_p2 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22839681 22839681) (.lf 24817208 26273203)) (.spT (.lf 22818325 22818325) (.lf 24817208 26249061))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_61_p3 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10531629 10531629) (.lf 11564337 12204397)) (.spT (.lf 10515473 10515473) (.lf 11553065 12193126))) (.lf 17342265 17342265)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_61_p4 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10499389 10499389) (.lf 11530567 12170930)) (.spT (.lf 10483377 10483377) (.lf 11519317 12159680))) (.lf 17316406 17316406)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_61_p5 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22797243 22797243) (.lf 24788342 26229159)) (.spT (.lf 22776432 22776432) (.lf 24776221 26204916))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_61_p6 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10467436 10467436) (.lf 11508027 12142574)) (.spT (.lf 10451567 10451567) (.lf 11491186 12125733))) (.lf 17290823 17290823)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_61_p7 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10435768 10435768) (.lf 11474378 12109226)) (.spT (.lf 10420039 10420039) (.lf 11463172 12098021))) (.lf 17265512 17265512)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_61_p8 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22755887 22755887) (.lf 24752008 26192029)) (.spT (.lf 22735606 22735606) (.lf 24739916 26167846))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_61_p9 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10404380 10404380) (.lf 11446400 12080944)) (.spT (.lf 10388790 10388790) (.lf 11435211 12064160))) (.lf 16745707 17693975)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_61_p10 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10373269 10373269) (.lf 11418468 12047794)) (.spT (.lf 10357816 10357816) (.lf 11407306 12036632))) (.lf 16704843 17652708)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_61_p11 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22715584 22715584) (.lf 24715791 26142921)) (.spT (.lf 22695818 22695818) (.lf 24703729 26130859))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_61 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10596989 10596989) (.lf 11625531 12275326)) (.spT (.lf 10580538 10580538) (.lf 11608476 12252587))) (.lf 17394825 17394825)) (.spT (.spC (.spT (.lf 10564161 10564161) (.lf 11597261 12241674)) (.spT (.lf 10547859 10547859) (.lf 11574566 12218979))) (.lf 17368403 17368403))) (.spC (.spT (.lf 22839681 22839681) (.lf 24817208 26273203)) (.spT (.lf 22818325 22818325) (.lf 24817208 26249061)))) (.spT (.spC (.spT (.spC (.spT (.lf 10531629 10531629) (.lf 11564337 12204397)) (.spT (.lf 10515473 10515473) (.lf 11553065 12193126))) (.lf 17342265 17342265)) (.spT (.spC (.spT (.lf 10499389 10499389) (.lf 11530567 12170930)) (.spT (.lf 10483377 10483377) (.lf 11519317 12159680))) (.lf 17316406 17316406))) (.spC (.spT (.lf 22797243 22797243) (.lf 24788342 26229159)) (.spT (.lf 22776432 22776432) (.lf 24776221 26204916))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10467436 10467436) (.lf 11508027 12142574)) (.spT (.lf 10451567 10451567) (.lf 11491186 12125733))) (.lf 17290823 17290823)) (.spT (.spC (.spT (.lf 10435768 10435768) (.lf 11474378 12109226)) (.spT (.lf 10420039 10420039) (.lf 11463172 12098021))) (.lf 17265512 17265512))) (.spC (.spT (.lf 22755887 22755887) (.lf 24752008 26192029)) (.spT (.lf 22735606 22735606) (.lf 24739916 26167846)))) (.spT (.spC (.spT (.spC (.spT (.lf 10404380 10404380) (.lf 11446400 12080944)) (.spT (.lf 10388790 10388790) (.lf 11435211 12064160))) (.lf 16745707 17693975)) (.spT (.spC (.spT (.lf 10373269 10373269) (.lf 11418468 12047794)) (.spT (.lf 10357816 10357816) (.lf 11407306 12036632))) (.lf 16704843 17652708))) (.spC (.spT (.lf 22715584 22715584) (.lf 24715791 26142921)) (.spT (.lf 22695818 22695818) (.lf 24703729 26130859)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩) (by decide +kernel) c4_B1a_sub_61_p0 c4_B1a_sub_61_p1) c4_B1a_sub_61_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩) (by decide +kernel) c4_B1a_sub_61_p3 c4_B1a_sub_61_p4) c4_B1a_sub_61_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩) (by decide +kernel) c4_B1a_sub_61_p6 c4_B1a_sub_61_p7) c4_B1a_sub_61_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩) (by decide +kernel) c4_B1a_sub_61_p9 c4_B1a_sub_61_p10) c4_B1a_sub_61_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11165977 11165977) (.lf 12147904 12842932)) (.spT (.lf 11146850 11146850) (.lf 12136041 12825137))) (.lf 17859521 17859521)) (.spT (.spC (.spT (.lf 11127816 11127816) (.lf 12118145 12807650)) (.spT (.lf 11108875 11108875) (.lf 12100393 12789898))) (.lf 17827983 17827983))) (.spC (.spT (.lf 23222017 23222017) (.lf 25137297 26644771)) (.spT (.lf 23195701 23195701) (.lf 25112821 26608056)))) (.spT (.spC (.spT (.spC (.spT (.lf 11090026 11090026) (.lf 12078134 12766185)) (.spT (.lf 11071267 11071267) (.lf 12060415 12754372))) (.lf 17796799 17796799)) (.spT (.spC (.spT (.lf 11052599 11052599) (.lf 12048649 12731107)) (.spT (.lf 11034021 11034021) (.lf 12025071 12707528))) (.lf 17765966 17765966))) (.spC (.spT (.lf 23169731 23169731) (.lf 25092661 26582737)) (.spT (.lf 23144100 23144100) (.lf 25068168 26558244))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11015532 11015532) (.lf 12008428 12691628)) (.spT (.lf 10997132 10997132) (.lf 11996690 12674020))) (.lf 17735478 17735478)) (.spT (.spC (.spT (.lf 10978820 10978820) (.lf 11973992 12657497)) (.spT (.lf 10960595 10960595) (.lf 11962310 12639974))) (.lf 17705331 17705331))) (.spC (.spT (.lf 23118804 23118804) (.lf 25045814 26529843)) (.spT (.lf 23093838 23093838) (.lf 25033585 26517614)))) (.spT (.spC (.spT (.spC (.spT (.lf 10942456 10942456) (.lf 11945623 12625724)) (.spT (.lf 10924404 10924404) (.lf 11928142 12602415))) (.lf 17675518 17675518)) (.spT (.spC (.spT (.lf 10906437 10906437) (.lf 11910706 12584027)) (.spT (.lf 10888555 10888555) (.lf 11899074 12566579))) (.lf 17646036 17646036))) (.spC (.spT (.lf 23069197 23069197) (.lf 25009126 26492335)) (.spT (.lf 23044877 23044877) (.lf 24984727 26467936)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10870758 10870758) (.lf 11876854 12546685)) (.spT (.lf 10853044 10853044) (.lf 11859482 12529312))) (.lf 17616880 17616880)) (.spT (.spC (.spT (.lf 10835413 10835413) (.lf 11847889 12512887)) (.spT (.lf 10817864 10817864) (.lf 11830551 12495549))) (.lf 17588046 17588046))) (.spC (.spT (.lf 23020873 23020873) (.lf 24963002 26435713)) (.spT (.lf 22997179 22997179) (.lf 24963002 26423524)))) (.spT (.spC (.spT (.spC (.spT (.lf 10800398 10800398) (.lf 11808059 12474837)) (.spT (.lf 10783013 10783013) (.lf 11796550 12463329))) (.lf 17559527 17559527)) (.spT (.spC (.spT (.lf 10765708 10765708) (.lf 11779202 12443069)) (.spT (.lf 10748484 10748484) (.lf 11767722 12425848))) (.lf 17531321 17531321))) (.spC (.spT (.lf 22973793 22973793) (.lf 24926436 26390660)) (.spT (.lf 22950709 22950709) (.lf 24914276 26378501))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10731340 10731340) (.lf 11750937 12405619)) (.spT (.lf 10714275 10714275) (.lf 11733741 12388422))) (.lf 17503423 17503423)) (.spT (.spC (.spT (.lf 10697288 10697288) (.lf 11716614 12372254)) (.spT (.lf 10680379 10680379) (.lf 11699460 12355099))) (.lf 17475828 17475828))) (.spC (.spT (.lf 22927924 22927924) (.lf 24893687 26355857)) (.spT (.lf 22905432 22905432) (.lf 24869353 26331523)))) (.spT (.spC (.spT (.spC (.spT (.lf 10663548 10663548) (.lf 11688393 12341979)) (.spT (.lf 10646794 10646794) (.lf 11671304 12324891))) (.lf 17448533 17448533)) (.spT (.spC (.spT (.lf 10630117 10630117) (.lf 11653803 12308231)) (.spT (.lf 10613515 10613515) (.lf 11636707 12291135))) (.lf 17421533 17421533))) (.spC (.spT (.lf 22883230 22883230) (.lf 24860681 26309952)) (.spT (.lf 22861315 22861315) (.lf 24836332 26285602)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10596989 10596989) (.lf 11625531 12275326)) (.spT (.lf 10580538 10580538) (.lf 11608476 12252587))) (.lf 17394825 17394825)) (.spT (.spC (.spT (.lf 10564161 10564161) (.lf 11597261 12241674)) (.spT (.lf 10547859 10547859) (.lf 11574566 12218979))) (.lf 17368403 17368403))) (.spC (.spT (.lf 22839681 22839681) (.lf 24817208 26273203)) (.spT (.lf 22818325 22818325) (.lf 24817208 26249061)))) (.spT (.spC (.spT (.spC (.spT (.lf 10531629 10531629) (.lf 11564337 12204397)) (.spT (.lf 10515473 10515473) (.lf 11553065 12193126))) (.lf 17342265 17342265)) (.spT (.spC (.spT (.lf 10499389 10499389) (.lf 11530567 12170930)) (.spT (.lf 10483377 10483377) (.lf 11519317 12159680))) (.lf 17316406 17316406))) (.spC (.spT (.lf 22797243 22797243) (.lf 24788342 26229159)) (.spT (.lf 22776432 22776432) (.lf 24776221 26204916))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10467436 10467436) (.lf 11508027 12142574)) (.spT (.lf 10451567 10451567) (.lf 11491186 12125733))) (.lf 17290823 17290823)) (.spT (.spC (.spT (.lf 10435768 10435768) (.lf 11474378 12109226)) (.spT (.lf 10420039 10420039) (.lf 11463172 12098021))) (.lf 17265512 17265512))) (.spC (.spT (.lf 22755887 22755887) (.lf 24752008 26192029)) (.spT (.lf 22735606 22735606) (.lf 24739916 26167846)))) (.spT (.spC (.spT (.spC (.spT (.lf 10404380 10404380) (.lf 11446400 12080944)) (.spT (.lf 10388790 10388790) (.lf 11435211 12064160))) (.lf 16745707 17693975)) (.spT (.spC (.spT (.lf 10373269 10373269) (.lf 11418468 12047794)) (.spT (.lf 10357816 10357816) (.lf 11407306 12036632))) (.lf 16704843 17652708))) (.spC (.spT (.lf 22715584 22715584) (.lf 24715791 26142921)) (.spT (.lf 22695818 22695818) (.lf 24703729 26130859)))))) = true) :=
  ⟨c4_B1a_sub_59, c4_B1a_sub_60, c4_B1a_sub_61⟩
