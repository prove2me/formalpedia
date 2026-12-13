-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P00_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:48:51.29153+00:00
-- url     : https://prove2.me/submissions/723da29a-f89b-49e2-b0b1-3ed4bc46919c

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

private theorem c4_B13_sub_34_p0 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13555214 27801962) (.lf 17010465 34978252)) (.spT (.lf 13356909 27439417) (.lf 16927568 34712981))) (.spC (.spT (.lf 13291917 27211212) (.lf 16845202 34449385)) (.spT (.lf 13227205 27000416) (.lf 16763190 34203350)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_34_p1 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13162701 26644144) (.lf 16681442 33942275)) (.spT (.lf 13033711 26452088) (.lf 16600149 33714653))) (.spC (.spT (.lf 12970378 26180609) (.lf 16519487 33472414)) (.spT (.lf 12855534 25919347) (.lf 16455083 33247002)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_34_p2 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12793797 25734915) (.lf 16376061 33027379)) (.spT (.lf 12743919 25428412) (.lf 16312216 32819885))) (.spC (.spT (.lf 12694138 25250133) (.lf 16248496 32612733)) (.spT (.lf 12644648 25072960) (.lf 16185149 32406856)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_34_p3 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12343911 24897460) (.lf 16122659 32203040)) (.spT (.lf 12295787 24737373) (.lf 16059803 32014471))) (.spC (.spT (.lf 12259775 24586244) (.lf 16012768 31842029)) (.spT (.lf 12211979 24178023) (.lf 15950340 31654745)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_34_p4 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 12176642 24155179) (.lf 15904185 31486014)) (.spT (.lf 12129216 23997899) (.lf 15842241 31300182))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_34_p5 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 12093646 23725803) (.lf 15795783 31130077)) (.spT (.spC (.lf 12046497 23600715) (.lf 12046497 23600715)) (.lf 15734201 30976122))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_34_p6 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 12023334 23447035) (.lf 12023334 23447035)) (.lf 15703947 30808260)) (.spT (.spC (.lf 11988178 23330805) (.lf 11871106 23237148)) (.lf 15658029 30670506))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_34_p7 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9940637 19438669) (.lf 11836293 23137511)) (.spT (.lf 9874886 19375927) (.lf 11812948 23067474))) (.lf 15612111 30502379)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_34_p8 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 11674846 22825426) (.spT (.lf 9826156 19151473) (.lf 11754654 22916636))) (.lf 15566461 30365431)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_34_p9 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9807061 19090852) (.lf 11731811 22848698)) (.spT (.lf 9788055 19007190) (.lf 11709075 22757754))) (.lf 15521156 30230341)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_34_p10 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9764205 18958865) (.lf 11680544 22700289)) (.spT (.lf 9735766 18890380) (.lf 11646523 22620907))) (.lf 15483336 30086627)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_34_p11 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9712022 18827051) (.lf 11618120 22548480)) (.spT (.lf 9693109 18760766) (.lf 11595494 22474947))) (.lf 15445576 29950742)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_34_p12 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9674168 18701297) (.lf 11572836 22408221)) (.spT (.lf 9565073 18629566) (.lf 11550277 22329264))) (.lf 15400369 29822657)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_34_p13 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9631851 18572711) (.lf 11522215 22263420)) (.spT (.lf 9613039 18512406) (.lf 11499710 22195907))) (.lf 15362953 29687972)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_34_p14 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9504607 18363764) (.lf 11477261 22129740)) (.spT (.lf 9481368 18305624) (.lf 11449199 22062392))) (.lf 15325464 29553012)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_34_p15 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9462904 18241624) (.lf 11426903 21991076)) (.spT (.lf 9444349 18192961) (.lf 11404497 21935062))) (.lf 15295619 29433500)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_34_p16 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9419362 18134684) (.lf 11374324 21866884)) (.spT (.lf 9410200 18071927) (.lf 11363260 21800497))) (.lf 15265774 29314120)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_34 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 13555214 27801962) (.lf 17010465 34978252)) (.spT (.lf 13356909 27439417) (.lf 16927568 34712981))) (.spC (.spT (.lf 13291917 27211212) (.lf 16845202 34449385)) (.spT (.lf 13227205 27000416) (.lf 16763190 34203350)))) (.spC (.spC (.spT (.lf 13162701 26644144) (.lf 16681442 33942275)) (.spT (.lf 13033711 26452088) (.lf 16600149 33714653))) (.spC (.spT (.lf 12970378 26180609) (.lf 16519487 33472414)) (.spT (.lf 12855534 25919347) (.lf 16455083 33247002))))) (.spC (.spC (.spC (.spT (.lf 12793797 25734915) (.lf 16376061 33027379)) (.spT (.lf 12743919 25428412) (.lf 16312216 32819885))) (.spC (.spT (.lf 12694138 25250133) (.lf 16248496 32612733)) (.spT (.lf 12644648 25072960) (.lf 16185149 32406856)))) (.spC (.spC (.spT (.lf 12343911 24897460) (.lf 16122659 32203040)) (.spT (.lf 12295787 24737373) (.lf 16059803 32014471))) (.spC (.spT (.lf 12259775 24586244) (.lf 16012768 31842029)) (.spT (.lf 12211979 24178023) (.lf 15950340 31654745)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12176642 24155179) (.lf 15904185 31486014)) (.spT (.lf 12129216 23997899) (.lf 15842241 31300182))) (.spC (.spT (.lf 12093646 23725803) (.lf 15795783 31130077)) (.spT (.spC (.lf 12046497 23600715) (.lf 12046497 23600715)) (.lf 15734201 30976122)))) (.spC (.spC (.spT (.spC (.lf 12023334 23447035) (.lf 12023334 23447035)) (.lf 15703947 30808260)) (.spT (.spC (.lf 11988178 23330805) (.lf 11871106 23237148)) (.lf 15658029 30670506))) (.spC (.spT (.spC (.spT (.lf 9940637 19438669) (.lf 11836293 23137511)) (.spT (.lf 9874886 19375927) (.lf 11812948 23067474))) (.lf 15612111 30502379)) (.spT (.spC (.lf 11674846 22825426) (.spT (.lf 9826156 19151473) (.lf 11754654 22916636))) (.lf 15566461 30365431))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9807061 19090852) (.lf 11731811 22848698)) (.spT (.lf 9788055 19007190) (.lf 11709075 22757754))) (.lf 15521156 30230341)) (.spT (.spC (.spT (.lf 9764205 18958865) (.lf 11680544 22700289)) (.spT (.lf 9735766 18890380) (.lf 11646523 22620907))) (.lf 15483336 30086627))) (.spC (.spT (.spC (.spT (.lf 9712022 18827051) (.lf 11618120 22548480)) (.spT (.lf 9693109 18760766) (.lf 11595494 22474947))) (.lf 15445576 29950742)) (.spT (.spC (.spT (.lf 9674168 18701297) (.lf 11572836 22408221)) (.spT (.lf 9565073 18629566) (.lf 11550277 22329264))) (.lf 15400369 29822657)))) (.spC (.spC (.spT (.spC (.spT (.lf 9631851 18572711) (.lf 11522215 22263420)) (.spT (.lf 9613039 18512406) (.lf 11499710 22195907))) (.lf 15362953 29687972)) (.spT (.spC (.spT (.lf 9504607 18363764) (.lf 11477261 22129740)) (.spT (.lf 9481368 18305624) (.lf 11449199 22062392))) (.lf 15325464 29553012))) (.spC (.spT (.spC (.spT (.lf 9462904 18241624) (.lf 11426903 21991076)) (.spT (.lf 9444349 18192961) (.lf 11404497 21935062))) (.lf 15295619 29433500)) (.spT (.spC (.spT (.lf 9419362 18134684) (.lf 11374324 21866884)) (.spT (.lf 9410200 18071927) (.lf 11363260 21800497))) (.lf 15265774 29314120))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B13_sub_34_p0 c4_B13_sub_34_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B13_sub_34_p2 c4_B13_sub_34_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) c4_B13_sub_34_p4 c4_B13_sub_34_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) c4_B13_sub_34_p6 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩) (by decide +kernel) c4_B13_sub_34_p7 c4_B13_sub_34_p8))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩) (by decide +kernel) c4_B13_sub_34_p9 c4_B13_sub_34_p10) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩) (by decide +kernel) c4_B13_sub_34_p11 c4_B13_sub_34_p12)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩) (by decide +kernel) c4_B13_sub_34_p13 c4_B13_sub_34_p14) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩) (by decide +kernel) c4_B13_sub_34_p15 c4_B13_sub_34_p16)))))

private theorem c4_B13_sub_35_p0 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9387600 18017851) (.lf 11335970 21737466)) (.spT (.lf 9373895 17962602) (.lf 11319421 21676787))) (.lf 15221700 29190782)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_35_p1 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9355605 17906165) (.lf 11297334 21613103)) (.spT (.lf 9337368 17852830) (.lf 11275312 21552542))) (.lf 15191999 29079404)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_35_p2 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9319149 17714107) (.lf 11253311 21494516)) (.spT (.lf 9300947 17655553) (.lf 11231332 21428579))) (.lf 15162357 28968228)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_35_p3 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9282799 17698129) (.lf 11209418 21376219)) (.spT (.lf 9264633 17552116) (.lf 11187481 21310410))) (.lf 15132771 28857284)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_35_p4 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9246555 17509695) (.lf 11165652 21260657)) (.spT (.lf 9150344 17371493) (.lf 11154705 21205923))) (.lf 15103244 28746598)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_35_p5 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9133905 17409257) (.lf 11134665 21149808)) (.spT (.lf 9116169 17351658) (.lf 11113044 21084946))) (.lf 15073774 28643454)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_35_p6 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9093978 17218098) (.lf 11085992 21028908)) (.spT (.lf 9085123 17211098) (.lf 11075197 20974935))) (.lf 15051722 28533179)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_35_p7 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9067396 17162718) (.lf 11053587 20919211)) (.spT (.lf 9049720 17073080) (.lf 11032040 20865343))) (.lf 15022353 28430387)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_35_p8 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9036615 17027372) (.lf 11016064 20814144)) (.spT (.lf 9018966 16980979) (.lf 10994549 20760355))) (.lf 15000598 28335959)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_35_p9 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9005771 16936425) (.lf 10978464 20710273)) (.spT (.lf 8992560 16882909) (.lf 10962359 20651220))) (.lf 14971329 28233516)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_35_p10 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8975014 16838880) (.lf 10940969 20599838)) (.spT (.lf 8966223 16799699) (.lf 10930253 20556974))) (.lf 14942116 28145907)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_35_p11 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8944324 16750039) (.lf 10903557 20498137)) (.spT (.lf 8850446 16625816) (.lf 10892857 20455336))) (.lf 14920250 28043864)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_35_p12 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8837458 16576388) (.lf 10876872 20400288)) (.spT (.lf 8820096 16541162) (.lf 10855503 20357550))) (.lf 14898355 27956311)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_35_p13 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8811491 16486437) (.lf 10844912 20299102)) (.spT (.lf 8794146 16451246) (.lf 10823564 20256405))) (.lf 14883820 27869101)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_35_p14 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8785098 16415197) (.lf 10812428 20216441)) (.spT (.lf 8768155 16370395) (.lf 10791575 20164308))) (.lf 14854792 27782104)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_35_p15 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8751137 16319069) (.lf 10770630 20105618)) (.spT (.lf 8734210 16284727) (.lf 10749797 20063952))) (.lf 14840300 27695149)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_35 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9387600 18017851) (.lf 11335970 21737466)) (.spT (.lf 9373895 17962602) (.lf 11319421 21676787))) (.lf 15221700 29190782)) (.spT (.spC (.spT (.lf 9355605 17906165) (.lf 11297334 21613103)) (.spT (.lf 9337368 17852830) (.lf 11275312 21552542))) (.lf 15191999 29079404))) (.spC (.spT (.spC (.spT (.lf 9319149 17714107) (.lf 11253311 21494516)) (.spT (.lf 9300947 17655553) (.lf 11231332 21428579))) (.lf 15162357 28968228)) (.spT (.spC (.spT (.lf 9282799 17698129) (.lf 11209418 21376219)) (.spT (.lf 9264633 17552116) (.lf 11187481 21310410))) (.lf 15132771 28857284)))) (.spC (.spC (.spT (.spC (.spT (.lf 9246555 17509695) (.lf 11165652 21260657)) (.spT (.lf 9150344 17371493) (.lf 11154705 21205923))) (.lf 15103244 28746598)) (.spT (.spC (.spT (.lf 9133905 17409257) (.lf 11134665 21149808)) (.spT (.lf 9116169 17351658) (.lf 11113044 21084946))) (.lf 15073774 28643454))) (.spC (.spT (.spC (.spT (.lf 9093978 17218098) (.lf 11085992 21028908)) (.spT (.lf 9085123 17211098) (.lf 11075197 20974935))) (.lf 15051722 28533179)) (.spT (.spC (.spT (.lf 9067396 17162718) (.lf 11053587 20919211)) (.spT (.lf 9049720 17073080) (.lf 11032040 20865343))) (.lf 15022353 28430387))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9036615 17027372) (.lf 11016064 20814144)) (.spT (.lf 9018966 16980979) (.lf 10994549 20760355))) (.lf 15000598 28335959)) (.spT (.spC (.spT (.lf 9005771 16936425) (.lf 10978464 20710273)) (.spT (.lf 8992560 16882909) (.lf 10962359 20651220))) (.lf 14971329 28233516))) (.spC (.spT (.spC (.spT (.lf 8975014 16838880) (.lf 10940969 20599838)) (.spT (.lf 8966223 16799699) (.lf 10930253 20556974))) (.lf 14942116 28145907)) (.spT (.spC (.spT (.lf 8944324 16750039) (.lf 10903557 20498137)) (.spT (.lf 8850446 16625816) (.lf 10892857 20455336))) (.lf 14920250 28043864)))) (.spC (.spC (.spT (.spC (.spT (.lf 8837458 16576388) (.lf 10876872 20400288)) (.spT (.lf 8820096 16541162) (.lf 10855503 20357550))) (.lf 14898355 27956311)) (.spT (.spC (.spT (.lf 8811491 16486437) (.lf 10844912 20299102)) (.spT (.lf 8794146 16451246) (.lf 10823564 20256405))) (.lf 14883820 27869101))) (.spC (.spT (.spC (.spT (.lf 8785098 16415197) (.lf 10812428 20216441)) (.spT (.lf 8768155 16370395) (.lf 10791575 20164308))) (.lf 14854792 27782104)) (.spT (.spC (.spT (.lf 8751137 16319069) (.lf 10770630 20105618)) (.spT (.lf 8734210 16284727) (.lf 10749797 20063952))) (.lf 14840300 27695149)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) c4_B13_sub_35_p0 c4_B13_sub_35_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) c4_B13_sub_35_p2 c4_B13_sub_35_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) c4_B13_sub_35_p4 c4_B13_sub_35_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) c4_B13_sub_35_p6 c4_B13_sub_35_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) c4_B13_sub_35_p8 c4_B13_sub_35_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) c4_B13_sub_35_p10 c4_B13_sub_35_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) c4_B13_sub_35_p12 c4_B13_sub_35_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) c4_B13_sub_35_p14 c4_B13_sub_35_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 13555214 27801962) (.lf 17010465 34978252)) (.spT (.lf 13356909 27439417) (.lf 16927568 34712981))) (.spC (.spT (.lf 13291917 27211212) (.lf 16845202 34449385)) (.spT (.lf 13227205 27000416) (.lf 16763190 34203350)))) (.spC (.spC (.spT (.lf 13162701 26644144) (.lf 16681442 33942275)) (.spT (.lf 13033711 26452088) (.lf 16600149 33714653))) (.spC (.spT (.lf 12970378 26180609) (.lf 16519487 33472414)) (.spT (.lf 12855534 25919347) (.lf 16455083 33247002))))) (.spC (.spC (.spC (.spT (.lf 12793797 25734915) (.lf 16376061 33027379)) (.spT (.lf 12743919 25428412) (.lf 16312216 32819885))) (.spC (.spT (.lf 12694138 25250133) (.lf 16248496 32612733)) (.spT (.lf 12644648 25072960) (.lf 16185149 32406856)))) (.spC (.spC (.spT (.lf 12343911 24897460) (.lf 16122659 32203040)) (.spT (.lf 12295787 24737373) (.lf 16059803 32014471))) (.spC (.spT (.lf 12259775 24586244) (.lf 16012768 31842029)) (.spT (.lf 12211979 24178023) (.lf 15950340 31654745)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12176642 24155179) (.lf 15904185 31486014)) (.spT (.lf 12129216 23997899) (.lf 15842241 31300182))) (.spC (.spT (.lf 12093646 23725803) (.lf 15795783 31130077)) (.spT (.spC (.lf 12046497 23600715) (.lf 12046497 23600715)) (.lf 15734201 30976122)))) (.spC (.spC (.spT (.spC (.lf 12023334 23447035) (.lf 12023334 23447035)) (.lf 15703947 30808260)) (.spT (.spC (.lf 11988178 23330805) (.lf 11871106 23237148)) (.lf 15658029 30670506))) (.spC (.spT (.spC (.spT (.lf 9940637 19438669) (.lf 11836293 23137511)) (.spT (.lf 9874886 19375927) (.lf 11812948 23067474))) (.lf 15612111 30502379)) (.spT (.spC (.lf 11674846 22825426) (.spT (.lf 9826156 19151473) (.lf 11754654 22916636))) (.lf 15566461 30365431))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9807061 19090852) (.lf 11731811 22848698)) (.spT (.lf 9788055 19007190) (.lf 11709075 22757754))) (.lf 15521156 30230341)) (.spT (.spC (.spT (.lf 9764205 18958865) (.lf 11680544 22700289)) (.spT (.lf 9735766 18890380) (.lf 11646523 22620907))) (.lf 15483336 30086627))) (.spC (.spT (.spC (.spT (.lf 9712022 18827051) (.lf 11618120 22548480)) (.spT (.lf 9693109 18760766) (.lf 11595494 22474947))) (.lf 15445576 29950742)) (.spT (.spC (.spT (.lf 9674168 18701297) (.lf 11572836 22408221)) (.spT (.lf 9565073 18629566) (.lf 11550277 22329264))) (.lf 15400369 29822657)))) (.spC (.spC (.spT (.spC (.spT (.lf 9631851 18572711) (.lf 11522215 22263420)) (.spT (.lf 9613039 18512406) (.lf 11499710 22195907))) (.lf 15362953 29687972)) (.spT (.spC (.spT (.lf 9504607 18363764) (.lf 11477261 22129740)) (.spT (.lf 9481368 18305624) (.lf 11449199 22062392))) (.lf 15325464 29553012))) (.spC (.spT (.spC (.spT (.lf 9462904 18241624) (.lf 11426903 21991076)) (.spT (.lf 9444349 18192961) (.lf 11404497 21935062))) (.lf 15295619 29433500)) (.spT (.spC (.spT (.lf 9419362 18134684) (.lf 11374324 21866884)) (.spT (.lf 9410200 18071927) (.lf 11363260 21800497))) (.lf 15265774 29314120))))))) = true) ∧
    (evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9387600 18017851) (.lf 11335970 21737466)) (.spT (.lf 9373895 17962602) (.lf 11319421 21676787))) (.lf 15221700 29190782)) (.spT (.spC (.spT (.lf 9355605 17906165) (.lf 11297334 21613103)) (.spT (.lf 9337368 17852830) (.lf 11275312 21552542))) (.lf 15191999 29079404))) (.spC (.spT (.spC (.spT (.lf 9319149 17714107) (.lf 11253311 21494516)) (.spT (.lf 9300947 17655553) (.lf 11231332 21428579))) (.lf 15162357 28968228)) (.spT (.spC (.spT (.lf 9282799 17698129) (.lf 11209418 21376219)) (.spT (.lf 9264633 17552116) (.lf 11187481 21310410))) (.lf 15132771 28857284)))) (.spC (.spC (.spT (.spC (.spT (.lf 9246555 17509695) (.lf 11165652 21260657)) (.spT (.lf 9150344 17371493) (.lf 11154705 21205923))) (.lf 15103244 28746598)) (.spT (.spC (.spT (.lf 9133905 17409257) (.lf 11134665 21149808)) (.spT (.lf 9116169 17351658) (.lf 11113044 21084946))) (.lf 15073774 28643454))) (.spC (.spT (.spC (.spT (.lf 9093978 17218098) (.lf 11085992 21028908)) (.spT (.lf 9085123 17211098) (.lf 11075197 20974935))) (.lf 15051722 28533179)) (.spT (.spC (.spT (.lf 9067396 17162718) (.lf 11053587 20919211)) (.spT (.lf 9049720 17073080) (.lf 11032040 20865343))) (.lf 15022353 28430387))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9036615 17027372) (.lf 11016064 20814144)) (.spT (.lf 9018966 16980979) (.lf 10994549 20760355))) (.lf 15000598 28335959)) (.spT (.spC (.spT (.lf 9005771 16936425) (.lf 10978464 20710273)) (.spT (.lf 8992560 16882909) (.lf 10962359 20651220))) (.lf 14971329 28233516))) (.spC (.spT (.spC (.spT (.lf 8975014 16838880) (.lf 10940969 20599838)) (.spT (.lf 8966223 16799699) (.lf 10930253 20556974))) (.lf 14942116 28145907)) (.spT (.spC (.spT (.lf 8944324 16750039) (.lf 10903557 20498137)) (.spT (.lf 8850446 16625816) (.lf 10892857 20455336))) (.lf 14920250 28043864)))) (.spC (.spC (.spT (.spC (.spT (.lf 8837458 16576388) (.lf 10876872 20400288)) (.spT (.lf 8820096 16541162) (.lf 10855503 20357550))) (.lf 14898355 27956311)) (.spT (.spC (.spT (.lf 8811491 16486437) (.lf 10844912 20299102)) (.spT (.lf 8794146 16451246) (.lf 10823564 20256405))) (.lf 14883820 27869101))) (.spC (.spT (.spC (.spT (.lf 8785098 16415197) (.lf 10812428 20216441)) (.spT (.lf 8768155 16370395) (.lf 10791575 20164308))) (.lf 14854792 27782104)) (.spT (.spC (.spT (.lf 8751137 16319069) (.lf 10770630 20105618)) (.spT (.lf 8734210 16284727) (.lf 10749797 20063952))) (.lf 14840300 27695149)))))) = true) :=
  ⟨c4_B13_sub_34, c4_B13_sub_35⟩
