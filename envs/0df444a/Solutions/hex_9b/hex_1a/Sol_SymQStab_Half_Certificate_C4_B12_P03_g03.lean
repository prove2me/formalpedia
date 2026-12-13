-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P03_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:46:24.133676+00:00
-- url     : https://prove2.me/submissions/2f5b9fd3-13fb-4cc2-a3ea-825d2d64aec9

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
import Definitions.hex_b9.hex_4d.Def_YuHalf_Cert_Data_C4_B12_Base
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

private theorem c4_B12_sub_102_p0 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15972062 17010008) (.lf 18585672 19768819)) (.spT (.lf 15972062 16982836) (.lf 18585672 19741647))) (.lf 28844383 30703933)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_102_p1 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15972062 16972692) (.lf 18585672 19731503)) (.spT (.lf 15979846 16953233) (.lf 18594729 19713388))) (.lf 28937131 30657559)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_102_p2 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15981515 16942988) (.lf 18596672 19703432)) (.spT (.lf 15989338 16923432) (.lf 18605775 19685227))) (.lf 28844376 30611190)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_102_p3 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15981496 16905539) (.lf 18596650 19665979)) (.spT (.lf 15981496 16887325) (.lf 18596650 19647765))) (.lf 28951260 30579066)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_102_p4 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15987660 16873403) (.lf 18603822 19634908)) (.spT (.lf 16068157 16926632) (.lf 18612888 19616776))) (.lf 28872552 30442532)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_102_p5 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16061974 16912980) (.lf 18605726 19602089)) (.spT (.lf 16004956 16892123) (.lf 18623949 19583866))) (.lf 28872552 30407718)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_102_p6 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15997107 16880802) (.lf 18614815 19571225)) (.spT (.lf 15997107 16862570) (.lf 18614815 19552993))) (.lf 28886656 30363901)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_102_p7 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16004918 16842018) (.lf 18623905 19533754)) (.spT (.lf 16004918 16823777) (.lf 18623905 19515514))) (.lf 28900761 30331700)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_102_p8 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16011121 16812483) (.lf 18631123 19505262)) (.spT (.lf 16011121 16803403) (.lf 18631123 19496182))) (.lf 28914921 30299328)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_102_p9 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16028443 16790412) (.lf 18651279 19486104)) (.spT (.lf 16093422 16764356) (.lf 18642154 19458730))) (.lf 29007895 30252841)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_102_p10 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16091745 16754456) (.lf 18640211 19448549)) (.spT (.lf 16034544 16733663) (.lf 18658379 19430381))) (.lf 29022046 30220629)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_102_p11 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16042378 16731164) (.lf 18667494 19429200)) (.spT (.lf 16042378 16712987) (.lf 18667494 19411023))) (.lf 28989691 30141833)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_102_p12 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16107475 16694954) (.lf 18658432 19391680)) (.spT (.lf 16050218 16674140) (.lf 18676618 19373495))) (.lf 29003860 30109549)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_102_p13 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16051179 16664799) (.lf 18677736 19364315)) (.spT (.lf 16051179 16646559) (.lf 18677736 19346075))) (.lf 29018029 30077231)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_102_p14 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16088373 16673649) (.lf 18678565 19336803)) (.spT (.lf 16104131 16652746) (.lf 18696859 19318509))) (.lf 28985583 29998333)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_102_p15 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16075463 16613926) (.lf 18705993 19317526)) (.spT (.lf 16111998 16632157) (.lf 18705993 19299223))) (.lf 28999743 29965960)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_102 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15972062 17010008) (.lf 18585672 19768819)) (.spT (.lf 15972062 16982836) (.lf 18585672 19741647))) (.lf 28844383 30703933)) (.spT (.spC (.spT (.lf 15972062 16972692) (.lf 18585672 19731503)) (.spT (.lf 15979846 16953233) (.lf 18594729 19713388))) (.lf 28937131 30657559))) (.spC (.spT (.spC (.spT (.lf 15981515 16942988) (.lf 18596672 19703432)) (.spT (.lf 15989338 16923432) (.lf 18605775 19685227))) (.lf 28844376 30611190)) (.spT (.spC (.spT (.lf 15981496 16905539) (.lf 18596650 19665979)) (.spT (.lf 15981496 16887325) (.lf 18596650 19647765))) (.lf 28951260 30579066)))) (.spC (.spC (.spT (.spC (.spT (.lf 15987660 16873403) (.lf 18603822 19634908)) (.spT (.lf 16068157 16926632) (.lf 18612888 19616776))) (.lf 28872552 30442532)) (.spT (.spC (.spT (.lf 16061974 16912980) (.lf 18605726 19602089)) (.spT (.lf 16004956 16892123) (.lf 18623949 19583866))) (.lf 28872552 30407718))) (.spC (.spT (.spC (.spT (.lf 15997107 16880802) (.lf 18614815 19571225)) (.spT (.lf 15997107 16862570) (.lf 18614815 19552993))) (.lf 28886656 30363901)) (.spT (.spC (.spT (.lf 16004918 16842018) (.lf 18623905 19533754)) (.spT (.lf 16004918 16823777) (.lf 18623905 19515514))) (.lf 28900761 30331700))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16011121 16812483) (.lf 18631123 19505262)) (.spT (.lf 16011121 16803403) (.lf 18631123 19496182))) (.lf 28914921 30299328)) (.spT (.spC (.spT (.lf 16028443 16790412) (.lf 18651279 19486104)) (.spT (.lf 16093422 16764356) (.lf 18642154 19458730))) (.lf 29007895 30252841))) (.spC (.spT (.spC (.spT (.lf 16091745 16754456) (.lf 18640211 19448549)) (.spT (.lf 16034544 16733663) (.lf 18658379 19430381))) (.lf 29022046 30220629)) (.spT (.spC (.spT (.lf 16042378 16731164) (.lf 18667494 19429200)) (.spT (.lf 16042378 16712987) (.lf 18667494 19411023))) (.lf 28989691 30141833)))) (.spC (.spC (.spT (.spC (.spT (.lf 16107475 16694954) (.lf 18658432 19391680)) (.spT (.lf 16050218 16674140) (.lf 18676618 19373495))) (.lf 29003860 30109549)) (.spT (.spC (.spT (.lf 16051179 16664799) (.lf 18677736 19364315)) (.spT (.lf 16051179 16646559) (.lf 18677736 19346075))) (.lf 29018029 30077231))) (.spC (.spT (.spC (.spT (.lf 16088373 16673649) (.lf 18678565 19336803)) (.spT (.lf 16104131 16652746) (.lf 18696859 19318509))) (.lf 28985583 29998333)) (.spT (.spC (.spT (.lf 16075463 16613926) (.lf 18705993 19317526)) (.spT (.lf 16111998 16632157) (.lf 18705993 19299223))) (.lf 28999743 29965960)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩) (by decide +kernel) c4_B12_sub_102_p0 c4_B12_sub_102_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩) (by decide +kernel) c4_B12_sub_102_p2 c4_B12_sub_102_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩) (by decide +kernel) c4_B12_sub_102_p4 c4_B12_sub_102_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩) (by decide +kernel) c4_B12_sub_102_p6 c4_B12_sub_102_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩) (by decide +kernel) c4_B12_sub_102_p8 c4_B12_sub_102_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩) (by decide +kernel) c4_B12_sub_102_p10 c4_B12_sub_102_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩) (by decide +kernel) c4_B12_sub_102_p12 c4_B12_sub_102_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩) (by decide +kernel) c4_B12_sub_102_p14 c4_B12_sub_102_p15))))

private theorem c4_B12_sub_103_p0 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16111691 16610795) (.lf 18705637 19277809)) (.spT (.lf 16111691 16610795) (.lf 18705637 19277809))) (.lf 29027595 29936470)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_103_p1 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16119558 16590214) (.lf 18714771 19258531)) (.spT (.lf 16119558 16571885) (.lf 18714771 19240201))) (.lf 29041768 29904067)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_103_p2 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16141504 16567175) (.lf 18740249 19239125)) (.spT (.lf 16141504 16548928) (.lf 18740249 19220877))) (.lf 29149390 29871616)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_103_p3 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16141542 16538615) (.lf 18740294 19210571)) (.spT (.lf 16149408 16528180) (.lf 18749427 19201439))) (.lf 29131111 29853451)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_103_p4 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16157282 16544131) (.lf 18758568 19182054)) (.spT (.lf 16165152 16533709) (.lf 18767705 19172917))) (.lf 29192097 29820986)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_103_p5 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16166117 16524391) (.lf 18768825 19163757)) (.spT (.lf 16174010 16513938) (.lf 18777989 19154593))) (.lf 29206351 29788503)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_103_p6 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16174010 16494521) (.lf 18777989 19135176)) (.spT (.lf 16181911 16484058) (.lf 18787163 19126002))) (.lf 29188036 29723452)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_103_p7 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16189813 16472514) (.lf 18796336 19115749)) (.spT (.lf 16197722 16462040) (.lf 18805518 19106566))) (.lf 29216553 29705188)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_103_p8 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16205596 16450595) (.lf 18814661 19096406)) (.spT (.lf 16205596 16432221) (.lf 18814661 19078033))) (.lf 29230757 29672620)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_103_p9 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16213502 16421680) (.lf 18823839 19068782)) (.spT (.lf 16221422 16411191) (.lf 18833034 19059586))) (.lf 29259303 29607372)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_103_p10 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16229351 16418078) (.lf 18842239 19049367)) (.spT (.lf 16237275 16407593) (.lf 18851439 19040167))) (.lf 29273603 29574708)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_103_p11 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16245207 16396069) (.lf 18860649 19029929)) (.spT (.lf 16245207 16368441) (.lf 18860649 19020720))) (.lf 29302205 29556344)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_103_p12 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16253140 16375323) (.lf 18869858 19010469)) (.spT (.lf 16279516 16364818) (.lf 18879076 19001251))) (.lf 29330834 29537951)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_103_p13 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16269020 16353291) (.lf 18888295 18991011)) (.spT (.lf 16276967 16342775) (.lf 18897522 18981784))) (.lf 29359492 29519551)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_103_p14 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16284915 16350699) (.lf 18906749 18972534)) (.spT (.lf 16292870 16340182) (.lf 18915986 18963297))) (.lf 29388177 29453962)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_103_p15 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16300826 16328661) (.lf 18925222 18953057)) (.spT (.lf 16308789 16318133) (.lf 18934467 18943811))) (.lf 29416891 29435480)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_103 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16111691 16610795) (.lf 18705637 19277809)) (.spT (.lf 16111691 16610795) (.lf 18705637 19277809))) (.lf 29027595 29936470)) (.spT (.spC (.spT (.lf 16119558 16590214) (.lf 18714771 19258531)) (.spT (.lf 16119558 16571885) (.lf 18714771 19240201))) (.lf 29041768 29904067))) (.spC (.spT (.spC (.spT (.lf 16141504 16567175) (.lf 18740249 19239125)) (.spT (.lf 16141504 16548928) (.lf 18740249 19220877))) (.lf 29149390 29871616)) (.spT (.spC (.spT (.lf 16141542 16538615) (.lf 18740294 19210571)) (.spT (.lf 16149408 16528180) (.lf 18749427 19201439))) (.lf 29131111 29853451)))) (.spC (.spC (.spT (.spC (.spT (.lf 16157282 16544131) (.lf 18758568 19182054)) (.spT (.lf 16165152 16533709) (.lf 18767705 19172917))) (.lf 29192097 29820986)) (.spT (.spC (.spT (.lf 16166117 16524391) (.lf 18768825 19163757)) (.spT (.lf 16174010 16513938) (.lf 18777989 19154593))) (.lf 29206351 29788503))) (.spC (.spT (.spC (.spT (.lf 16174010 16494521) (.lf 18777989 19135176)) (.spT (.lf 16181911 16484058) (.lf 18787163 19126002))) (.lf 29188036 29723452)) (.spT (.spC (.spT (.lf 16189813 16472514) (.lf 18796336 19115749)) (.spT (.lf 16197722 16462040) (.lf 18805518 19106566))) (.lf 29216553 29705188))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16205596 16450595) (.lf 18814661 19096406)) (.spT (.lf 16205596 16432221) (.lf 18814661 19078033))) (.lf 29230757 29672620)) (.spT (.spC (.spT (.lf 16213502 16421680) (.lf 18823839 19068782)) (.spT (.lf 16221422 16411191) (.lf 18833034 19059586))) (.lf 29259303 29607372))) (.spC (.spT (.spC (.spT (.lf 16229351 16418078) (.lf 18842239 19049367)) (.spT (.lf 16237275 16407593) (.lf 18851439 19040167))) (.lf 29273603 29574708)) (.spT (.spC (.spT (.lf 16245207 16396069) (.lf 18860649 19029929)) (.spT (.lf 16245207 16368441) (.lf 18860649 19020720))) (.lf 29302205 29556344)))) (.spC (.spC (.spT (.spC (.spT (.lf 16253140 16375323) (.lf 18869858 19010469)) (.spT (.lf 16279516 16364818) (.lf 18879076 19001251))) (.lf 29330834 29537951)) (.spT (.spC (.spT (.lf 16269020 16353291) (.lf 18888295 18991011)) (.spT (.lf 16276967 16342775) (.lf 18897522 18981784))) (.lf 29359492 29519551))) (.spC (.spT (.spC (.spT (.lf 16284915 16350699) (.lf 18906749 18972534)) (.spT (.lf 16292870 16340182) (.lf 18915986 18963297))) (.lf 29388177 29453962)) (.spT (.spC (.spT (.lf 16300826 16328661) (.lf 18925222 18953057)) (.spT (.lf 16308789 16318133) (.lf 18934467 18943811))) (.lf 29416891 29435480)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩) (by decide +kernel) c4_B12_sub_103_p0 c4_B12_sub_103_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩) (by decide +kernel) c4_B12_sub_103_p2 c4_B12_sub_103_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩) (by decide +kernel) c4_B12_sub_103_p4 c4_B12_sub_103_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩) (by decide +kernel) c4_B12_sub_103_p6 c4_B12_sub_103_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩) (by decide +kernel) c4_B12_sub_103_p8 c4_B12_sub_103_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩) (by decide +kernel) c4_B12_sub_103_p10 c4_B12_sub_103_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩) (by decide +kernel) c4_B12_sub_103_p12 c4_B12_sub_103_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩) (by decide +kernel) c4_B12_sub_103_p14 c4_B12_sub_103_p15))))

private theorem c4_B12_sub_104_p0 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39443884 44683029) (.lf 44581167 50516892)) (.spT (.lf 39405383 44536420) (.lf 44537652 50364590))) (.spC (.spT (.lf 39386133 44408754) (.lf 44515894 50234076)) (.spT (.lf 39366911 44281243) (.lf 44494168 50103722)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_104_p1 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39347632 44174956) (.lf 44472379 49994584)) (.spT (.lf 39328429 44047570) (.lf 44450675 49864358))) (.spC (.spT (.lf 39309226 44006927) (.lf 44428970 49734099)) (.spT (.lf 39309226 43898458) (.lf 44428970 49625630)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_104_p2 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39290097 43770826) (.lf 44407350 49495211)) (.spT (.lf 39270912 43665205) (.lf 44385667 49386795))) (.spC (.spT (.lf 39251765 43538086) (.lf 44364026 49256886)) (.spT (.lf 39232599 43432567) (.lf 44342364 49148575)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_104_p3 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39145900 43323974) (.lf 44342258 49039968)) (.spT (.lf 39126795 43218559) (.lf 44320617 48931764))) (.spC (.spT (.lf 39213359 43197129) (.lf 44320617 48823770)) (.spT (.lf 39107690 43070031) (.lf 44298976 48693925)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_104_p4 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39108156 42985792) (.lf 44299504 48609752)) (.spT (.lf 39108156 42877639) (.lf 44299504 48501599))) (.spC (.spT (.lf 39089069 42772304) (.lf 44277884 48393520)) (.spT (.lf 39175549 42664204) (.lf 44277884 48285420)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_104_p5 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39089069 42577724) (.lf 44277884 48198939)) (.spT (.lf 39089069 42469623) (.lf 44277884 48090839))) (.spC (.spT (.lf 39156421 42450685) (.lf 44256264 47982718)) (.spT (.lf 39156421 42364247) (.lf 44256264 47896280)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_104_p6 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39156421 42277672) (.lf 44256264 47809705)) (.spT (.lf 39156421 42169624) (.lf 44256264 47701657))) (.spC (.spT (.lf 39156411 42083208) (.lf 44256253 47615240)) (.spT (.lf 39132300 41994026) (.lf 44277873 47528760)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_104_p7 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39132309 41950742) (.lf 44277884 47442237)) (.spT (.lf 39175549 41907502) (.lf 44277884 47355757))) (.spC (.spT (.lf 39175540 41821044) (.lf 44277873 47269298)) (.spT (.lf 39194678 41731860) (.lf 44299504 47182776)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_104 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39443884 44683029) (.lf 44581167 50516892)) (.spT (.lf 39405383 44536420) (.lf 44537652 50364590))) (.spC (.spT (.lf 39386133 44408754) (.lf 44515894 50234076)) (.spT (.lf 39366911 44281243) (.lf 44494168 50103722)))) (.spC (.spC (.spT (.lf 39347632 44174956) (.lf 44472379 49994584)) (.spT (.lf 39328429 44047570) (.lf 44450675 49864358))) (.spC (.spT (.lf 39309226 44006927) (.lf 44428970 49734099)) (.spT (.lf 39309226 43898458) (.lf 44428970 49625630))))) (.spC (.spC (.spC (.spT (.lf 39290097 43770826) (.lf 44407350 49495211)) (.spT (.lf 39270912 43665205) (.lf 44385667 49386795))) (.spC (.spT (.lf 39251765 43538086) (.lf 44364026 49256886)) (.spT (.lf 39232599 43432567) (.lf 44342364 49148575)))) (.spC (.spC (.spT (.lf 39145900 43323974) (.lf 44342258 49039968)) (.spT (.lf 39126795 43218559) (.lf 44320617 48931764))) (.spC (.spT (.lf 39213359 43197129) (.lf 44320617 48823770)) (.spT (.lf 39107690 43070031) (.lf 44298976 48693925)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39108156 42985792) (.lf 44299504 48609752)) (.spT (.lf 39108156 42877639) (.lf 44299504 48501599))) (.spC (.spT (.lf 39089069 42772304) (.lf 44277884 48393520)) (.spT (.lf 39175549 42664204) (.lf 44277884 48285420)))) (.spC (.spC (.spT (.lf 39089069 42577724) (.lf 44277884 48198939)) (.spT (.lf 39089069 42469623) (.lf 44277884 48090839))) (.spC (.spT (.lf 39156421 42450685) (.lf 44256264 47982718)) (.spT (.lf 39156421 42364247) (.lf 44256264 47896280))))) (.spC (.spC (.spC (.spT (.lf 39156421 42277672) (.lf 44256264 47809705)) (.spT (.lf 39156421 42169624) (.lf 44256264 47701657))) (.spC (.spT (.lf 39156411 42083208) (.lf 44256253 47615240)) (.spT (.lf 39132300 41994026) (.lf 44277873 47528760)))) (.spC (.spC (.spT (.lf 39132309 41950742) (.lf 44277884 47442237)) (.spT (.lf 39175549 41907502) (.lf 44277884 47355757))) (.spC (.spT (.lf 39175540 41821044) (.lf 44277873 47269298)) (.spT (.lf 39194678 41731860) (.lf 44299504 47182776))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B12_sub_104_p0 c4_B12_sub_104_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B12_sub_104_p2 c4_B12_sub_104_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B12_sub_104_p4 c4_B12_sub_104_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B12_sub_104_p6 c4_B12_sub_104_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15972062 17010008) (.lf 18585672 19768819)) (.spT (.lf 15972062 16982836) (.lf 18585672 19741647))) (.lf 28844383 30703933)) (.spT (.spC (.spT (.lf 15972062 16972692) (.lf 18585672 19731503)) (.spT (.lf 15979846 16953233) (.lf 18594729 19713388))) (.lf 28937131 30657559))) (.spC (.spT (.spC (.spT (.lf 15981515 16942988) (.lf 18596672 19703432)) (.spT (.lf 15989338 16923432) (.lf 18605775 19685227))) (.lf 28844376 30611190)) (.spT (.spC (.spT (.lf 15981496 16905539) (.lf 18596650 19665979)) (.spT (.lf 15981496 16887325) (.lf 18596650 19647765))) (.lf 28951260 30579066)))) (.spC (.spC (.spT (.spC (.spT (.lf 15987660 16873403) (.lf 18603822 19634908)) (.spT (.lf 16068157 16926632) (.lf 18612888 19616776))) (.lf 28872552 30442532)) (.spT (.spC (.spT (.lf 16061974 16912980) (.lf 18605726 19602089)) (.spT (.lf 16004956 16892123) (.lf 18623949 19583866))) (.lf 28872552 30407718))) (.spC (.spT (.spC (.spT (.lf 15997107 16880802) (.lf 18614815 19571225)) (.spT (.lf 15997107 16862570) (.lf 18614815 19552993))) (.lf 28886656 30363901)) (.spT (.spC (.spT (.lf 16004918 16842018) (.lf 18623905 19533754)) (.spT (.lf 16004918 16823777) (.lf 18623905 19515514))) (.lf 28900761 30331700))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16011121 16812483) (.lf 18631123 19505262)) (.spT (.lf 16011121 16803403) (.lf 18631123 19496182))) (.lf 28914921 30299328)) (.spT (.spC (.spT (.lf 16028443 16790412) (.lf 18651279 19486104)) (.spT (.lf 16093422 16764356) (.lf 18642154 19458730))) (.lf 29007895 30252841))) (.spC (.spT (.spC (.spT (.lf 16091745 16754456) (.lf 18640211 19448549)) (.spT (.lf 16034544 16733663) (.lf 18658379 19430381))) (.lf 29022046 30220629)) (.spT (.spC (.spT (.lf 16042378 16731164) (.lf 18667494 19429200)) (.spT (.lf 16042378 16712987) (.lf 18667494 19411023))) (.lf 28989691 30141833)))) (.spC (.spC (.spT (.spC (.spT (.lf 16107475 16694954) (.lf 18658432 19391680)) (.spT (.lf 16050218 16674140) (.lf 18676618 19373495))) (.lf 29003860 30109549)) (.spT (.spC (.spT (.lf 16051179 16664799) (.lf 18677736 19364315)) (.spT (.lf 16051179 16646559) (.lf 18677736 19346075))) (.lf 29018029 30077231))) (.spC (.spT (.spC (.spT (.lf 16088373 16673649) (.lf 18678565 19336803)) (.spT (.lf 16104131 16652746) (.lf 18696859 19318509))) (.lf 28985583 29998333)) (.spT (.spC (.spT (.lf 16075463 16613926) (.lf 18705993 19317526)) (.spT (.lf 16111998 16632157) (.lf 18705993 19299223))) (.lf 28999743 29965960)))))) = true) ∧
    (evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16111691 16610795) (.lf 18705637 19277809)) (.spT (.lf 16111691 16610795) (.lf 18705637 19277809))) (.lf 29027595 29936470)) (.spT (.spC (.spT (.lf 16119558 16590214) (.lf 18714771 19258531)) (.spT (.lf 16119558 16571885) (.lf 18714771 19240201))) (.lf 29041768 29904067))) (.spC (.spT (.spC (.spT (.lf 16141504 16567175) (.lf 18740249 19239125)) (.spT (.lf 16141504 16548928) (.lf 18740249 19220877))) (.lf 29149390 29871616)) (.spT (.spC (.spT (.lf 16141542 16538615) (.lf 18740294 19210571)) (.spT (.lf 16149408 16528180) (.lf 18749427 19201439))) (.lf 29131111 29853451)))) (.spC (.spC (.spT (.spC (.spT (.lf 16157282 16544131) (.lf 18758568 19182054)) (.spT (.lf 16165152 16533709) (.lf 18767705 19172917))) (.lf 29192097 29820986)) (.spT (.spC (.spT (.lf 16166117 16524391) (.lf 18768825 19163757)) (.spT (.lf 16174010 16513938) (.lf 18777989 19154593))) (.lf 29206351 29788503))) (.spC (.spT (.spC (.spT (.lf 16174010 16494521) (.lf 18777989 19135176)) (.spT (.lf 16181911 16484058) (.lf 18787163 19126002))) (.lf 29188036 29723452)) (.spT (.spC (.spT (.lf 16189813 16472514) (.lf 18796336 19115749)) (.spT (.lf 16197722 16462040) (.lf 18805518 19106566))) (.lf 29216553 29705188))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16205596 16450595) (.lf 18814661 19096406)) (.spT (.lf 16205596 16432221) (.lf 18814661 19078033))) (.lf 29230757 29672620)) (.spT (.spC (.spT (.lf 16213502 16421680) (.lf 18823839 19068782)) (.spT (.lf 16221422 16411191) (.lf 18833034 19059586))) (.lf 29259303 29607372))) (.spC (.spT (.spC (.spT (.lf 16229351 16418078) (.lf 18842239 19049367)) (.spT (.lf 16237275 16407593) (.lf 18851439 19040167))) (.lf 29273603 29574708)) (.spT (.spC (.spT (.lf 16245207 16396069) (.lf 18860649 19029929)) (.spT (.lf 16245207 16368441) (.lf 18860649 19020720))) (.lf 29302205 29556344)))) (.spC (.spC (.spT (.spC (.spT (.lf 16253140 16375323) (.lf 18869858 19010469)) (.spT (.lf 16279516 16364818) (.lf 18879076 19001251))) (.lf 29330834 29537951)) (.spT (.spC (.spT (.lf 16269020 16353291) (.lf 18888295 18991011)) (.spT (.lf 16276967 16342775) (.lf 18897522 18981784))) (.lf 29359492 29519551))) (.spC (.spT (.spC (.spT (.lf 16284915 16350699) (.lf 18906749 18972534)) (.spT (.lf 16292870 16340182) (.lf 18915986 18963297))) (.lf 29388177 29453962)) (.spT (.spC (.spT (.lf 16300826 16328661) (.lf 18925222 18953057)) (.spT (.lf 16308789 16318133) (.lf 18934467 18943811))) (.lf 29416891 29435480)))))) = true) ∧
    (evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39443884 44683029) (.lf 44581167 50516892)) (.spT (.lf 39405383 44536420) (.lf 44537652 50364590))) (.spC (.spT (.lf 39386133 44408754) (.lf 44515894 50234076)) (.spT (.lf 39366911 44281243) (.lf 44494168 50103722)))) (.spC (.spC (.spT (.lf 39347632 44174956) (.lf 44472379 49994584)) (.spT (.lf 39328429 44047570) (.lf 44450675 49864358))) (.spC (.spT (.lf 39309226 44006927) (.lf 44428970 49734099)) (.spT (.lf 39309226 43898458) (.lf 44428970 49625630))))) (.spC (.spC (.spC (.spT (.lf 39290097 43770826) (.lf 44407350 49495211)) (.spT (.lf 39270912 43665205) (.lf 44385667 49386795))) (.spC (.spT (.lf 39251765 43538086) (.lf 44364026 49256886)) (.spT (.lf 39232599 43432567) (.lf 44342364 49148575)))) (.spC (.spC (.spT (.lf 39145900 43323974) (.lf 44342258 49039968)) (.spT (.lf 39126795 43218559) (.lf 44320617 48931764))) (.spC (.spT (.lf 39213359 43197129) (.lf 44320617 48823770)) (.spT (.lf 39107690 43070031) (.lf 44298976 48693925)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39108156 42985792) (.lf 44299504 48609752)) (.spT (.lf 39108156 42877639) (.lf 44299504 48501599))) (.spC (.spT (.lf 39089069 42772304) (.lf 44277884 48393520)) (.spT (.lf 39175549 42664204) (.lf 44277884 48285420)))) (.spC (.spC (.spT (.lf 39089069 42577724) (.lf 44277884 48198939)) (.spT (.lf 39089069 42469623) (.lf 44277884 48090839))) (.spC (.spT (.lf 39156421 42450685) (.lf 44256264 47982718)) (.spT (.lf 39156421 42364247) (.lf 44256264 47896280))))) (.spC (.spC (.spC (.spT (.lf 39156421 42277672) (.lf 44256264 47809705)) (.spT (.lf 39156421 42169624) (.lf 44256264 47701657))) (.spC (.spT (.lf 39156411 42083208) (.lf 44256253 47615240)) (.spT (.lf 39132300 41994026) (.lf 44277873 47528760)))) (.spC (.spC (.spT (.lf 39132309 41950742) (.lf 44277884 47442237)) (.spT (.lf 39175549 41907502) (.lf 44277884 47355757))) (.spC (.spT (.lf 39175540 41821044) (.lf 44277873 47269298)) (.spT (.lf 39194678 41731860) (.lf 44299504 47182776))))))) = true) :=
  ⟨c4_B12_sub_102, c4_B12_sub_103, c4_B12_sub_104⟩
