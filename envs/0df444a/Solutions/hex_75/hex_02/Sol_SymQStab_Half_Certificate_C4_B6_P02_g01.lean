-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P02_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:25:41.84908+00:00
-- url     : https://prove2.me/submissions/1932d635-a088-4177-b618-68e3aebb1672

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
import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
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

private theorem c4_B6_sub_52_p0 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10860359 14810235) (.lf 13176549 18001430)) (.spT (.lf 10839312 14765348) (.lf 13151014 17950359))) (.lf 22532486 30721049)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_52_p1 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10818080 14728853) (.lf 13125253 17907625)) (.spT (.lf 10797094 14684097) (.lf 13099792 17856703))) (.lf 22466538 30615477)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_52_p2 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10760939 14646570) (.lf 13086937 17816063)) (.spT (.lf 10704110 14611331) (.lf 13048820 17771592))) (.lf 22422700 30499119)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_52_p3 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10713848 14579901) (.lf 13029668 17735523)) (.spT (.lf 10672811 14508417) (.lf 13010665 17684849))) (.lf 22357137 30394163)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_52_p4 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10652077 14480476) (.lf 12985389 17650737)) (.spT (.lf 10631353 14436117) (.lf 12960126 17600210))) (.lf 22291997 30272495)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_52_p5 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10610609 14400265) (.lf 12934838 17558184)) (.spT (.lf 10595097 14367061) (.lf 12915927 17520363))) (.lf 22248501 30174225)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_52_p6 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10554304 14329574) (.lf 12896906 17478233)) (.spT (.lf 10533730 14291717) (.lf 12871766 17434238))) (.lf 22183256 30069846)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_52_p7 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10513187 14232649) (.lf 12846662 17394133)) (.spT (.lf 10492673 14194951) (.lf 12821596 17350266))) (.lf 22118392 29948928)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_52_p8 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10477671 14167187) (.lf 12803264 17317990)) (.spT (.lf 10437346 14128022) (.lf 12784501 17274208))) (.lf 22075980 29861221)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_52_p9 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10422077 14095055) (.lf 12765798 17236638)) (.spT (.lf 10406788 14062209) (.lf 12747070 17199184))) (.lf 22032905 29755395)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_52_p10 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10386512 14029009) (.lf 12722234 17159871)) (.spT (.lf 10366186 13997791) (.lf 12697338 17122526))) (.lf 21968460 29660683)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_52_p11 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10356082 13940883) (.lf 12684962 17087349)) (.spT (.lf 10335796 13909775) (.lf 12660114 17050076))) (.lf 21925553 29563745)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_52_p12 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10320842 13870381) (.lf 12641797 17006140)) (.spT (.lf 10300605 13839348) (.lf 12617010 16968958))) (.lf 21872366 29464665)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_52_p13 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10280507 13806586) (.lf 12592391 16930089)) (.spT (.lf 10245838 13760345) (.lf 12580021 16905350))) (.lf 21964440 29511427)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_52_p14 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10251011 13748592) (.lf 12556263 16863134)) (.spT (.lf 10216540 13708836) (.lf 12544049 16832598))) (.lf 21787094 29297254)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_52_p15 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10205893 13670320) (.lf 12530976 16790827)) (.spT (.lf 10173609 13639492) (.lf 12506333 16753863))) (.lf 21878808 29335436)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_52 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10860359 14810235) (.lf 13176549 18001430)) (.spT (.lf 10839312 14765348) (.lf 13151014 17950359))) (.lf 22532486 30721049)) (.spT (.spC (.spT (.lf 10818080 14728853) (.lf 13125253 17907625)) (.spT (.lf 10797094 14684097) (.lf 13099792 17856703))) (.lf 22466538 30615477))) (.spC (.spT (.spC (.spT (.lf 10760939 14646570) (.lf 13086937 17816063)) (.spT (.lf 10704110 14611331) (.lf 13048820 17771592))) (.lf 22422700 30499119)) (.spT (.spC (.spT (.lf 10713848 14579901) (.lf 13029668 17735523)) (.spT (.lf 10672811 14508417) (.lf 13010665 17684849))) (.lf 22357137 30394163)))) (.spC (.spC (.spT (.spC (.spT (.lf 10652077 14480476) (.lf 12985389 17650737)) (.spT (.lf 10631353 14436117) (.lf 12960126 17600210))) (.lf 22291997 30272495)) (.spT (.spC (.spT (.lf 10610609 14400265) (.lf 12934838 17558184)) (.spT (.lf 10595097 14367061) (.lf 12915927 17520363))) (.lf 22248501 30174225))) (.spC (.spT (.spC (.spT (.lf 10554304 14329574) (.lf 12896906 17478233)) (.spT (.lf 10533730 14291717) (.lf 12871766 17434238))) (.lf 22183256 30069846)) (.spT (.spC (.spT (.lf 10513187 14232649) (.lf 12846662 17394133)) (.spT (.lf 10492673 14194951) (.lf 12821596 17350266))) (.lf 22118392 29948928))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10477671 14167187) (.lf 12803264 17317990)) (.spT (.lf 10437346 14128022) (.lf 12784501 17274208))) (.lf 22075980 29861221)) (.spT (.spC (.spT (.lf 10422077 14095055) (.lf 12765798 17236638)) (.spT (.lf 10406788 14062209) (.lf 12747070 17199184))) (.lf 22032905 29755395))) (.spC (.spT (.spC (.spT (.lf 10386512 14029009) (.lf 12722234 17159871)) (.spT (.lf 10366186 13997791) (.lf 12697338 17122526))) (.lf 21968460 29660683)) (.spT (.spC (.spT (.lf 10356082 13940883) (.lf 12684962 17087349)) (.spT (.lf 10335796 13909775) (.lf 12660114 17050076))) (.lf 21925553 29563745)))) (.spC (.spC (.spT (.spC (.spT (.lf 10320842 13870381) (.lf 12641797 17006140)) (.spT (.lf 10300605 13839348) (.lf 12617010 16968958))) (.lf 21872366 29464665)) (.spT (.spC (.spT (.lf 10280507 13806586) (.lf 12592391 16930089)) (.spT (.lf 10245838 13760345) (.lf 12580021 16905350))) (.lf 21964440 29511427))) (.spC (.spT (.spC (.spT (.lf 10251011 13748592) (.lf 12556263 16863134)) (.spT (.lf 10216540 13708836) (.lf 12544049 16832598))) (.lf 21787094 29297254)) (.spT (.spC (.spT (.lf 10205893 13670320) (.lf 12530976 16790827)) (.spT (.lf 10173609 13639492) (.lf 12506333 16753863))) (.lf 21878808 29335436)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) c4_B6_sub_52_p0 c4_B6_sub_52_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) c4_B6_sub_52_p2 c4_B6_sub_52_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) c4_B6_sub_52_p4 c4_B6_sub_52_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) c4_B6_sub_52_p6 c4_B6_sub_52_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) c4_B6_sub_52_p8 c4_B6_sub_52_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) c4_B6_sub_52_p10 c4_B6_sub_52_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) c4_B6_sub_52_p12 c4_B6_sub_52_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) c4_B6_sub_52_p14 c4_B6_sub_52_p15))))

private theorem c4_B6_sub_53_p0 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 44032288 61343078) (.lf 44032288 61343078)) (.spC (.lf 43307652 60490565) (.lf 43307652 60490565))) (.spC (.spC (.lf 42720730 59882166) (.lf 42720730 59882166)) (.spC (.lf 41975601 58888660) (.lf 41975601 58888660)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_53_p1 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 41427536 58351751) (.lf 41427536 58351751)) (.spC (.lf 40905677 57829893) (.lf 40905677 57829893))) (.spC (.spC (.lf 40424895 57308034) (.lf 40424895 57308034)) (.spC (.lf 39836754 56602265) (.lf 39836754 56602265)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_53_p2 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 39472360 56283367) (.lf 39472360 56283367)) (.spC (.lf 38936882 55594895) (.lf 38936882 55594895))) (.spC (.spC (.lf 38561044 54992225) (.lf 38561044 54992225)) (.spC (.lf 38373124 54503634) (.lf 38373124 54503634)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_53_p3 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 38111758 54018918) (.lf 38093149 53888654)) (.spC (.lf 37926028 53536021) (.spT (.lf 33226869 46838737) (.lf 37888991 53424910)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_53_p4 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33055958 46581755) (.lf 37778238 53222460)) (.spT (.lf 32991396 46391814) (.lf 37704452 53019550))) (.spC (.spT (.lf 32895117 46190876) (.lf 37594420 52799270)) (.spT (.lf 32830932 46056989) (.lf 37521065 52579205)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_53 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 44032288 61343078) (.lf 44032288 61343078)) (.spC (.lf 43307652 60490565) (.lf 43307652 60490565))) (.spC (.spC (.lf 42720730 59882166) (.lf 42720730 59882166)) (.spC (.lf 41975601 58888660) (.lf 41975601 58888660)))) (.spC (.spC (.spC (.lf 41427536 58351751) (.lf 41427536 58351751)) (.spC (.lf 40905677 57829893) (.lf 40905677 57829893))) (.spC (.spC (.lf 40424895 57308034) (.lf 40424895 57308034)) (.spC (.lf 39836754 56602265) (.lf 39836754 56602265))))) (.spC (.spC (.spC (.spC (.lf 39472360 56283367) (.lf 39472360 56283367)) (.spC (.lf 38936882 55594895) (.lf 38936882 55594895))) (.spC (.spC (.lf 38561044 54992225) (.lf 38561044 54992225)) (.spC (.lf 38373124 54503634) (.lf 38373124 54503634)))) (.spC (.spC (.spC (.lf 38111758 54018918) (.lf 38093149 53888654)) (.spC (.lf 37926028 53536021) (.spT (.lf 33226869 46838737) (.lf 37888991 53424910)))) (.spC (.spC (.spT (.lf 33055958 46581755) (.lf 37778238 53222460)) (.spT (.lf 32991396 46391814) (.lf 37704452 53019550))) (.spC (.spT (.lf 32895117 46190876) (.lf 37594420 52799270)) (.spT (.lf 32830932 46056989) (.lf 37521065 52579205))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B6_sub_53_p0 c4_B6_sub_53_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B6_sub_53_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) c4_B6_sub_53_p3 c4_B6_sub_53_p4)))

private theorem c4_B6_sub_54_p0 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32732478 45805538) (.lf 37408546 52381259)) (.spT (.lf 32668610 45635888) (.lf 37335554 52198779))) (.spC (.spT (.lf 32604866 45466569) (.lf 37262704 52016654)) (.spT (.lf 32541247 45297580) (.lf 37189996 51834884)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_54_p1 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32461923 45132045) (.lf 37099341 51653413)) (.spT (.lf 32398583 45018018) (.lf 37026952 51454344))) (.spC (.spT (.lf 32278919 44792516) (.lf 36972722 51291627)) (.spT (.lf 32288008 44696914) (.lf 36900580 51111273)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_54_p2 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32153067 44493932) (.lf 36828569 50967704)) (.spT (.lf 32090329 44326912) (.lf 36756708 50788053))) (.spC (.spT (.lf 32043414 44193022) (.lf 36702970 50644717)) (.spT (.lf 31924917 44059168) (.lf 36649233 50501415)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_54_p3 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31862807 43893516) (.lf 36577930 50323230)) (.spT (.lf 31816178 43778025) (.lf 36524402 50198330))) (.spC (.spT (.lf 31769550 43644708) (.lf 36470873 50055604)) (.spT (.lf 31723058 43511765) (.lf 36417501 49913279)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_54_p4 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31748077 43432836) (.lf 36364688 49754042)) (.spT (.lf 31630696 43246994) (.lf 36311472 49629870))) (.spC (.spT (.lf 31584377 43132238) (.lf 36258298 49505767)) (.spT (.lf 31553548 43014590) (.lf 36222907 49381898)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_54_p5 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31507304 42899965) (.lf 36169820 49257941)) (.spT (.lf 31476550 42782604) (.lf 36134515 49134374))) (.spC (.spT (.lf 31430479 42668437) (.lf 36081627 49010911)) (.spT (.lf 31399786 42568923) (.lf 36046391 48905203)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_54_p6 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31369508 42452713) (.lf 36011633 48782883)) (.spT (.lf 31338904 42406189) (.lf 35976500 48659916))) (.spC (.spT (.lf 31308300 42236801) (.lf 35941366 48554619)) (.spT (.lf 31277755 42137771) (.lf 35906302 48449425)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_54_p7 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31247277 42038957) (.lf 35871314 48344461)) (.spT (.lf 31216777 42080057) (.lf 35836300 48239421))) (.spC (.spT (.lf 31186299 41981073) (.lf 35801312 48134423)) (.spT (.lf 31155844 41742483) (.lf 35766350 48029537)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_54 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 32732478 45805538) (.lf 37408546 52381259)) (.spT (.lf 32668610 45635888) (.lf 37335554 52198779))) (.spC (.spT (.lf 32604866 45466569) (.lf 37262704 52016654)) (.spT (.lf 32541247 45297580) (.lf 37189996 51834884)))) (.spC (.spC (.spT (.lf 32461923 45132045) (.lf 37099341 51653413)) (.spT (.lf 32398583 45018018) (.lf 37026952 51454344))) (.spC (.spT (.lf 32278919 44792516) (.lf 36972722 51291627)) (.spT (.lf 32288008 44696914) (.lf 36900580 51111273))))) (.spC (.spC (.spC (.spT (.lf 32153067 44493932) (.lf 36828569 50967704)) (.spT (.lf 32090329 44326912) (.lf 36756708 50788053))) (.spC (.spT (.lf 32043414 44193022) (.lf 36702970 50644717)) (.spT (.lf 31924917 44059168) (.lf 36649233 50501415)))) (.spC (.spC (.spT (.lf 31862807 43893516) (.lf 36577930 50323230)) (.spT (.lf 31816178 43778025) (.lf 36524402 50198330))) (.spC (.spT (.lf 31769550 43644708) (.lf 36470873 50055604)) (.spT (.lf 31723058 43511765) (.lf 36417501 49913279)))))) (.spC (.spC (.spC (.spC (.spT (.lf 31748077 43432836) (.lf 36364688 49754042)) (.spT (.lf 31630696 43246994) (.lf 36311472 49629870))) (.spC (.spT (.lf 31584377 43132238) (.lf 36258298 49505767)) (.spT (.lf 31553548 43014590) (.lf 36222907 49381898)))) (.spC (.spC (.spT (.lf 31507304 42899965) (.lf 36169820 49257941)) (.spT (.lf 31476550 42782604) (.lf 36134515 49134374))) (.spC (.spT (.lf 31430479 42668437) (.lf 36081627 49010911)) (.spT (.lf 31399786 42568923) (.lf 36046391 48905203))))) (.spC (.spC (.spC (.spT (.lf 31369508 42452713) (.lf 36011633 48782883)) (.spT (.lf 31338904 42406189) (.lf 35976500 48659916))) (.spC (.spT (.lf 31308300 42236801) (.lf 35941366 48554619)) (.spT (.lf 31277755 42137771) (.lf 35906302 48449425)))) (.spC (.spC (.spT (.lf 31247277 42038957) (.lf 35871314 48344461)) (.spT (.lf 31216777 42080057) (.lf 35836300 48239421))) (.spC (.spT (.lf 31186299 41981073) (.lf 35801312 48134423)) (.spT (.lf 31155844 41742483) (.lf 35766350 48029537))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) c4_B6_sub_54_p0 c4_B6_sub_54_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) c4_B6_sub_54_p2 c4_B6_sub_54_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) c4_B6_sub_54_p4 c4_B6_sub_54_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) c4_B6_sub_54_p6 c4_B6_sub_54_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10860359 14810235) (.lf 13176549 18001430)) (.spT (.lf 10839312 14765348) (.lf 13151014 17950359))) (.lf 22532486 30721049)) (.spT (.spC (.spT (.lf 10818080 14728853) (.lf 13125253 17907625)) (.spT (.lf 10797094 14684097) (.lf 13099792 17856703))) (.lf 22466538 30615477))) (.spC (.spT (.spC (.spT (.lf 10760939 14646570) (.lf 13086937 17816063)) (.spT (.lf 10704110 14611331) (.lf 13048820 17771592))) (.lf 22422700 30499119)) (.spT (.spC (.spT (.lf 10713848 14579901) (.lf 13029668 17735523)) (.spT (.lf 10672811 14508417) (.lf 13010665 17684849))) (.lf 22357137 30394163)))) (.spC (.spC (.spT (.spC (.spT (.lf 10652077 14480476) (.lf 12985389 17650737)) (.spT (.lf 10631353 14436117) (.lf 12960126 17600210))) (.lf 22291997 30272495)) (.spT (.spC (.spT (.lf 10610609 14400265) (.lf 12934838 17558184)) (.spT (.lf 10595097 14367061) (.lf 12915927 17520363))) (.lf 22248501 30174225))) (.spC (.spT (.spC (.spT (.lf 10554304 14329574) (.lf 12896906 17478233)) (.spT (.lf 10533730 14291717) (.lf 12871766 17434238))) (.lf 22183256 30069846)) (.spT (.spC (.spT (.lf 10513187 14232649) (.lf 12846662 17394133)) (.spT (.lf 10492673 14194951) (.lf 12821596 17350266))) (.lf 22118392 29948928))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10477671 14167187) (.lf 12803264 17317990)) (.spT (.lf 10437346 14128022) (.lf 12784501 17274208))) (.lf 22075980 29861221)) (.spT (.spC (.spT (.lf 10422077 14095055) (.lf 12765798 17236638)) (.spT (.lf 10406788 14062209) (.lf 12747070 17199184))) (.lf 22032905 29755395))) (.spC (.spT (.spC (.spT (.lf 10386512 14029009) (.lf 12722234 17159871)) (.spT (.lf 10366186 13997791) (.lf 12697338 17122526))) (.lf 21968460 29660683)) (.spT (.spC (.spT (.lf 10356082 13940883) (.lf 12684962 17087349)) (.spT (.lf 10335796 13909775) (.lf 12660114 17050076))) (.lf 21925553 29563745)))) (.spC (.spC (.spT (.spC (.spT (.lf 10320842 13870381) (.lf 12641797 17006140)) (.spT (.lf 10300605 13839348) (.lf 12617010 16968958))) (.lf 21872366 29464665)) (.spT (.spC (.spT (.lf 10280507 13806586) (.lf 12592391 16930089)) (.spT (.lf 10245838 13760345) (.lf 12580021 16905350))) (.lf 21964440 29511427))) (.spC (.spT (.spC (.spT (.lf 10251011 13748592) (.lf 12556263 16863134)) (.spT (.lf 10216540 13708836) (.lf 12544049 16832598))) (.lf 21787094 29297254)) (.spT (.spC (.spT (.lf 10205893 13670320) (.lf 12530976 16790827)) (.spT (.lf 10173609 13639492) (.lf 12506333 16753863))) (.lf 21878808 29335436)))))) = true) ∧
    (evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 44032288 61343078) (.lf 44032288 61343078)) (.spC (.lf 43307652 60490565) (.lf 43307652 60490565))) (.spC (.spC (.lf 42720730 59882166) (.lf 42720730 59882166)) (.spC (.lf 41975601 58888660) (.lf 41975601 58888660)))) (.spC (.spC (.spC (.lf 41427536 58351751) (.lf 41427536 58351751)) (.spC (.lf 40905677 57829893) (.lf 40905677 57829893))) (.spC (.spC (.lf 40424895 57308034) (.lf 40424895 57308034)) (.spC (.lf 39836754 56602265) (.lf 39836754 56602265))))) (.spC (.spC (.spC (.spC (.lf 39472360 56283367) (.lf 39472360 56283367)) (.spC (.lf 38936882 55594895) (.lf 38936882 55594895))) (.spC (.spC (.lf 38561044 54992225) (.lf 38561044 54992225)) (.spC (.lf 38373124 54503634) (.lf 38373124 54503634)))) (.spC (.spC (.spC (.lf 38111758 54018918) (.lf 38093149 53888654)) (.spC (.lf 37926028 53536021) (.spT (.lf 33226869 46838737) (.lf 37888991 53424910)))) (.spC (.spC (.spT (.lf 33055958 46581755) (.lf 37778238 53222460)) (.spT (.lf 32991396 46391814) (.lf 37704452 53019550))) (.spC (.spT (.lf 32895117 46190876) (.lf 37594420 52799270)) (.spT (.lf 32830932 46056989) (.lf 37521065 52579205))))))) = true) ∧
    (evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 32732478 45805538) (.lf 37408546 52381259)) (.spT (.lf 32668610 45635888) (.lf 37335554 52198779))) (.spC (.spT (.lf 32604866 45466569) (.lf 37262704 52016654)) (.spT (.lf 32541247 45297580) (.lf 37189996 51834884)))) (.spC (.spC (.spT (.lf 32461923 45132045) (.lf 37099341 51653413)) (.spT (.lf 32398583 45018018) (.lf 37026952 51454344))) (.spC (.spT (.lf 32278919 44792516) (.lf 36972722 51291627)) (.spT (.lf 32288008 44696914) (.lf 36900580 51111273))))) (.spC (.spC (.spC (.spT (.lf 32153067 44493932) (.lf 36828569 50967704)) (.spT (.lf 32090329 44326912) (.lf 36756708 50788053))) (.spC (.spT (.lf 32043414 44193022) (.lf 36702970 50644717)) (.spT (.lf 31924917 44059168) (.lf 36649233 50501415)))) (.spC (.spC (.spT (.lf 31862807 43893516) (.lf 36577930 50323230)) (.spT (.lf 31816178 43778025) (.lf 36524402 50198330))) (.spC (.spT (.lf 31769550 43644708) (.lf 36470873 50055604)) (.spT (.lf 31723058 43511765) (.lf 36417501 49913279)))))) (.spC (.spC (.spC (.spC (.spT (.lf 31748077 43432836) (.lf 36364688 49754042)) (.spT (.lf 31630696 43246994) (.lf 36311472 49629870))) (.spC (.spT (.lf 31584377 43132238) (.lf 36258298 49505767)) (.spT (.lf 31553548 43014590) (.lf 36222907 49381898)))) (.spC (.spC (.spT (.lf 31507304 42899965) (.lf 36169820 49257941)) (.spT (.lf 31476550 42782604) (.lf 36134515 49134374))) (.spC (.spT (.lf 31430479 42668437) (.lf 36081627 49010911)) (.spT (.lf 31399786 42568923) (.lf 36046391 48905203))))) (.spC (.spC (.spC (.spT (.lf 31369508 42452713) (.lf 36011633 48782883)) (.spT (.lf 31338904 42406189) (.lf 35976500 48659916))) (.spC (.spT (.lf 31308300 42236801) (.lf 35941366 48554619)) (.spT (.lf 31277755 42137771) (.lf 35906302 48449425)))) (.spC (.spC (.spT (.lf 31247277 42038957) (.lf 35871314 48344461)) (.spT (.lf 31216777 42080057) (.lf 35836300 48239421))) (.spC (.spT (.lf 31186299 41981073) (.lf 35801312 48134423)) (.spT (.lf 31155844 41742483) (.lf 35766350 48029537))))))) = true) :=
  ⟨c4_B6_sub_52, c4_B6_sub_53, c4_B6_sub_54⟩
