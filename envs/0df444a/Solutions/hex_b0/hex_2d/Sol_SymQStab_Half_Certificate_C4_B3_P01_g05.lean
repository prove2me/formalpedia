-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P01_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:38:08.356225+00:00
-- url     : https://prove2.me/submissions/f734e0d3-b189-4b21-bbe1-e3ba8dededb8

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

private theorem c4_B3_sub_42_p0 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12147033 14531300) (.lf 14668116 17625356)) (.spT (.lf 12111411 14490190) (.lf 14625101 17575172))) (.lf 24675747 29742374)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_42_p1 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12089328 14455368) (.lf 14598433 17534725)) (.spT (.lf 12065762 14418685) (.lf 14569976 17492040))) (.lf 24692276 29689153)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_42_p2 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12030410 14377560) (.lf 14527287 17441910)) (.spT (.lf 12006913 14340985) (.lf 14498914 17399350))) (.lf 24619929 29632855)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_42_p3 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11984551 14306362) (.lf 14471910 17359030)) (.spT (.lf 11949576 14265998) (.lf 14429677 17309758))) (.lf 24559910 29541596)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_42_p4 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11814079 14231807) (.lf 14401925 17269713)) (.spT (.lf 11791049 14202637) (.lf 14373851 17234621))) (.lf 24564835 29534009)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_42_p5 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 11768048 14164071) (.lf 11768048 14164071)) (.lf 14345811 17190140)) (.spT (.spC (.lf 11801004 14079043) (.lf 11754906 14079043)) (.lf 14317806 17155134))) (.lf 24504950 29452543)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_42_p6 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 11717097 13990606) (.lf 11717097 13990606)) (.lf 14283700 17115166)) (.spT (.spC (.lf 11694302 14010688) (.spT (.lf 11533849 11533849) (.lf 11694302 13993558))) (.lf 14255911 17073482))) (.lf 24520805 29361673)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_42_p7 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11514762 11514762) (.lf 11677185 13974710)) (.spT (.lf 11495765 11495765) (.lf 11660097 13951926))) (.lf 14221157 17030037)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_42_p8 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11476859 11476859) (.lf 11643052 13934644)) (.spT (.lf 11458042 11458042) (.lf 11631682 13911904))) (.lf 14193435 16995385)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_42_p9 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24461027 29356101) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_42 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12147033 14531300) (.lf 14668116 17625356)) (.spT (.lf 12111411 14490190) (.lf 14625101 17575172))) (.lf 24675747 29742374)) (.spT (.spC (.spT (.lf 12089328 14455368) (.lf 14598433 17534725)) (.spT (.lf 12065762 14418685) (.lf 14569976 17492040))) (.lf 24692276 29689153))) (.spC (.spT (.spC (.spT (.lf 12030410 14377560) (.lf 14527287 17441910)) (.spT (.lf 12006913 14340985) (.lf 14498914 17399350))) (.lf 24619929 29632855)) (.spT (.spC (.spT (.lf 11984551 14306362) (.lf 14471910 17359030)) (.spT (.lf 11949576 14265998) (.lf 14429677 17309758))) (.lf 24559910 29541596)))) (.spC (.spC (.spT (.spC (.spT (.lf 11814079 14231807) (.lf 14401925 17269713)) (.spT (.lf 11791049 14202637) (.lf 14373851 17234621))) (.lf 24564835 29534009)) (.spT (.spC (.spT (.spC (.lf 11768048 14164071) (.lf 11768048 14164071)) (.lf 14345811 17190140)) (.spT (.spC (.lf 11801004 14079043) (.lf 11754906 14079043)) (.lf 14317806 17155134))) (.lf 24504950 29452543))) (.spC (.spT (.spC (.spT (.spC (.lf 11717097 13990606) (.lf 11717097 13990606)) (.lf 14283700 17115166)) (.spT (.spC (.lf 11694302 14010688) (.spT (.lf 11533849 11533849) (.lf 11694302 13993558))) (.lf 14255911 17073482))) (.lf 24520805 29361673)) (.spT (.spC (.spT (.spC (.spT (.lf 11514762 11514762) (.lf 11677185 13974710)) (.spT (.lf 11495765 11495765) (.lf 11660097 13951926))) (.lf 14221157 17030037)) (.spT (.spC (.spT (.lf 11476859 11476859) (.lf 11643052 13934644)) (.spT (.lf 11458042 11458042) (.lf 11631682 13911904))) (.lf 14193435 16995385))) (.lf 24461027 29356101))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) c4_B3_sub_42_p0 c4_B3_sub_42_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) c4_B3_sub_42_p2 c4_B3_sub_42_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) c4_B3_sub_42_p4 c4_B3_sub_42_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) c4_B3_sub_42_p6 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩) (by decide +kernel) c4_B3_sub_42_p7 c4_B3_sub_42_p8) c4_B3_sub_42_p9))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12147033 14531300) (.lf 14668116 17625356)) (.spT (.lf 12111411 14490190) (.lf 14625101 17575172))) (.lf 24675747 29742374)) (.spT (.spC (.spT (.lf 12089328 14455368) (.lf 14598433 17534725)) (.spT (.lf 12065762 14418685) (.lf 14569976 17492040))) (.lf 24692276 29689153))) (.spC (.spT (.spC (.spT (.lf 12030410 14377560) (.lf 14527287 17441910)) (.spT (.lf 12006913 14340985) (.lf 14498914 17399350))) (.lf 24619929 29632855)) (.spT (.spC (.spT (.lf 11984551 14306362) (.lf 14471910 17359030)) (.spT (.lf 11949576 14265998) (.lf 14429677 17309758))) (.lf 24559910 29541596)))) (.spC (.spC (.spT (.spC (.spT (.lf 11814079 14231807) (.lf 14401925 17269713)) (.spT (.lf 11791049 14202637) (.lf 14373851 17234621))) (.lf 24564835 29534009)) (.spT (.spC (.spT (.spC (.lf 11768048 14164071) (.lf 11768048 14164071)) (.lf 14345811 17190140)) (.spT (.spC (.lf 11801004 14079043) (.lf 11754906 14079043)) (.lf 14317806 17155134))) (.lf 24504950 29452543))) (.spC (.spT (.spC (.spT (.spC (.lf 11717097 13990606) (.lf 11717097 13990606)) (.lf 14283700 17115166)) (.spT (.spC (.lf 11694302 14010688) (.spT (.lf 11533849 11533849) (.lf 11694302 13993558))) (.lf 14255911 17073482))) (.lf 24520805 29361673)) (.spT (.spC (.spT (.spC (.spT (.lf 11514762 11514762) (.lf 11677185 13974710)) (.spT (.lf 11495765 11495765) (.lf 11660097 13951926))) (.lf 14221157 17030037)) (.spT (.spC (.spT (.lf 11476859 11476859) (.lf 11643052 13934644)) (.spT (.lf 11458042 11458042) (.lf 11631682 13911904))) (.lf 14193435 16995385))) (.lf 24461027 29356101))))) = true) :=
  c4_B3_sub_42
