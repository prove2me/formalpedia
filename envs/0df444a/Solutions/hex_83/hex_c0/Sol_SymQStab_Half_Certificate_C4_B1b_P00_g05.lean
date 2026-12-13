-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P00_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:42:25.230326+00:00
-- url     : https://prove2.me/submissions/b2efa82d-0354-45df-9cf0-c456f65dc72e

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_17_p0 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12075031 12075031) (.lf 13514199 15028384)) (.spT (.lf 12030123 12030123) (.lf 13474588 14982170))) (.lf 23088435 23088435)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_17_p1 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11985681 11985681) (.lf 13438579 14944021)) (.spT (.lf 11941697 11941697) (.lf 13392780 14891679))) (.lf 23011117 23011117)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_17_p2 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11898166 11898166) (.lf 13353746 14848437)) (.spT (.lf 11855080 11855080) (.lf 13321192 14802861))) (.lf 22935585 22935585)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_17_p3 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11812432 11812432) (.lf 13278637 14761841)) (.spT (.lf 11770215 11770215) (.lf 13239923 14723128))) (.lf 22861785 22861785)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_17_p4 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11728424 11728424) (.lf 13201156 14669260)) (.spT (.lf 11687051 11687051) (.lf 13162594 14624270))) (.lf 22789662 22789662)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_17_p5 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11646090 11646090) (.lf 13136886 14582820)) (.spT (.lf 11605536 11605536) (.lf 13085670 14544408))) (.lf 22719166 22719166)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_17_p6 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11565382 11565382) (.lf 13053784 14501627)) (.spT (.lf 11525622 11525622) (.lf 13015522 14456988))) (.lf 22650248 22650248)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_17_p7 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11486251 11486251) (.lf 12980103 14416651)) (.spT (.lf 11447263 11447263) (.lf 12948506 14378734))) (.lf 21391490 23779488)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_17_p8 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11408652 11408652) (.lf 12910586 14334447)) (.spT (.lf 11370414 11370414) (.lf 12879112 14296678))) (.lf 21308046 23685940)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_17_p9 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11332541 11332541) (.lf 12841442 14255032)) (.spT (.lf 11295031 11295031) (.lf 12803820 14211140))) (.lf 21224974 23659248)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_17_p10 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10680708 11887835) (.lf 12776922 14183688)) (.spT (.lf 10649447 11751398) (.lf 12739526 14140059))) (.lf 21185682 23568383)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_17_p11 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10627001 11722925) (.lf 12712674 14106552)) (.spT (.lf 10595928 11692724) (.lf 12675502 14069380))) (.lf 21146488 23510957)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_17_p12 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10565087 11656488) (.lf 12638609 14026227)) (.spT (.lf 10495179 11630261) (.lf 12613924 13995371))) (.lf 21064348 23427015)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_17_p13 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10511865 11598153) (.lf 12574941 13955954)) (.spT (.lf 10442329 11565949) (.lf 12550405 13919150))) (.lf 21025257 23378023)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_17_p14 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10416884 11540885) (.lf 12519823 13888352)) (.spT (.lf 10391465 11509952) (.lf 12489272 13851691))) (.lf 20975989 23285921)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_17_p15 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10364333 11476843) (.lf 12456663 13812467)) (.spT (.lf 10290514 11403617) (.lf 12426281 13782085))) (.lf 20914596 23272023)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_17 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12075031 12075031) (.lf 13514199 15028384)) (.spT (.lf 12030123 12030123) (.lf 13474588 14982170))) (.lf 23088435 23088435)) (.spT (.spC (.spT (.lf 11985681 11985681) (.lf 13438579 14944021)) (.spT (.lf 11941697 11941697) (.lf 13392780 14891679))) (.lf 23011117 23011117))) (.spC (.spT (.spC (.spT (.lf 11898166 11898166) (.lf 13353746 14848437)) (.spT (.lf 11855080 11855080) (.lf 13321192 14802861))) (.lf 22935585 22935585)) (.spT (.spC (.spT (.lf 11812432 11812432) (.lf 13278637 14761841)) (.spT (.lf 11770215 11770215) (.lf 13239923 14723128))) (.lf 22861785 22861785)))) (.spC (.spC (.spT (.spC (.spT (.lf 11728424 11728424) (.lf 13201156 14669260)) (.spT (.lf 11687051 11687051) (.lf 13162594 14624270))) (.lf 22789662 22789662)) (.spT (.spC (.spT (.lf 11646090 11646090) (.lf 13136886 14582820)) (.spT (.lf 11605536 11605536) (.lf 13085670 14544408))) (.lf 22719166 22719166))) (.spC (.spT (.spC (.spT (.lf 11565382 11565382) (.lf 13053784 14501627)) (.spT (.lf 11525622 11525622) (.lf 13015522 14456988))) (.lf 22650248 22650248)) (.spT (.spC (.spT (.lf 11486251 11486251) (.lf 12980103 14416651)) (.spT (.lf 11447263 11447263) (.lf 12948506 14378734))) (.lf 21391490 23779488))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11408652 11408652) (.lf 12910586 14334447)) (.spT (.lf 11370414 11370414) (.lf 12879112 14296678))) (.lf 21308046 23685940)) (.spT (.spC (.spT (.lf 11332541 11332541) (.lf 12841442 14255032)) (.spT (.lf 11295031 11295031) (.lf 12803820 14211140))) (.lf 21224974 23659248))) (.spC (.spT (.spC (.spT (.lf 10680708 11887835) (.lf 12776922 14183688)) (.spT (.lf 10649447 11751398) (.lf 12739526 14140059))) (.lf 21185682 23568383)) (.spT (.spC (.spT (.lf 10627001 11722925) (.lf 12712674 14106552)) (.spT (.lf 10595928 11692724) (.lf 12675502 14069380))) (.lf 21146488 23510957)))) (.spC (.spC (.spT (.spC (.spT (.lf 10565087 11656488) (.lf 12638609 14026227)) (.spT (.lf 10495179 11630261) (.lf 12613924 13995371))) (.lf 21064348 23427015)) (.spT (.spC (.spT (.lf 10511865 11598153) (.lf 12574941 13955954)) (.spT (.lf 10442329 11565949) (.lf 12550405 13919150))) (.lf 21025257 23378023))) (.spC (.spT (.spC (.spT (.lf 10416884 11540885) (.lf 12519823 13888352)) (.spT (.lf 10391465 11509952) (.lf 12489272 13851691))) (.lf 20975989 23285921)) (.spT (.spC (.spT (.lf 10364333 11476843) (.lf 12456663 13812467)) (.spT (.lf 10290514 11403617) (.lf 12426281 13782085))) (.lf 20914596 23272023)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩) (by decide +kernel) c4_B1b_sub_17_p0 c4_B1b_sub_17_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩) (by decide +kernel) c4_B1b_sub_17_p2 c4_B1b_sub_17_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩) (by decide +kernel) c4_B1b_sub_17_p4 c4_B1b_sub_17_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩) (by decide +kernel) c4_B1b_sub_17_p6 c4_B1b_sub_17_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩) (by decide +kernel) c4_B1b_sub_17_p8 c4_B1b_sub_17_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩) (by decide +kernel) c4_B1b_sub_17_p10 c4_B1b_sub_17_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩) (by decide +kernel) c4_B1b_sub_17_p12 c4_B1b_sub_17_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩) (by decide +kernel) c4_B1b_sub_17_p14 c4_B1b_sub_17_p15))))

private theorem c4_B1b_sub_18_p0 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10271585 11374735) (.lf 12403423 13748828)) (.spT (.spC (.lf 10241492 11345352) (.lf 10241492 11345352)) (.lf 12367085 13712490))) (.lf 20910483 23193640)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_18_p1 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 10217778 11311896) (.lf 10207799 11306907)) (.lf 12338448 13673552)) (.spT (.spC (.lf 10192905 11239530) (.lf 10192905 11239530)) (.lf 12308413 13643517))) (.lf 20849341 23114966)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_18_p2 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208773792153122444788065370112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 10172992 11217170) (.spT (.lf 9576296 9576296) (.lf 10143188 11237039))) (.lf 12284367 13616461)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_18_p3 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208773792153122444788065370112, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9560123 9560123) (.lf 10133341 11217983)) (.spT (.lf 9544020 9544020) (.lf 10113530 11208077))) (.lf 12248448 13580541)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_18_p4 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 20778188 23042290) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_18_p5 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208783463559679361821463019520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9527987 9527987) (.lf 10100284 11187319)) (.spT (.lf 9512023 9512023) (.lf 10085532 11172566))) (.lf 12218577 13544255)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_18_p6 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208783463559679361821463019520, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9496127 9496127) (.lf 10070742 11152276)) (.spT (.lf 9480300 9480300) (.lf 10056018 11137553))) (.lf 12194712 13514425)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_18_p7 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 20707272 23026087) (.lf 20707272 23026087)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_18_p8 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208793134966236278854860668928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9464541 9464541) (.lf 10043536 11123827)) (.spT (.lf 9448848 9448848) (.lf 10028909 11104325))) (.lf 12172227 13481713)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_18_p9 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208793134966236278854860668928, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9433223 9433223) (.lf 10013239 11090560)) (.spT (.lf 9417664 9417664) (.lf 9998585 11071022))) (.lf 12136911 13446397)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_18_p10 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 20646549 22947888) (.lf 20646549 22947888)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_18_p11 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208802806372793195888258318336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9402172 9402172) (.lf 9983743 11060198)) (.spT (.lf 9386745 9386745) (.lf 9974041 11040794))) (.lf 12111520 13416027)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_18_p12 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208802806372793195888258318336, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9371383 9371383) (.lf 9954503 11021722)) (.spT (.lf 9356086 9356086) (.lf 9944820 11012038))) (.lf 12087795 13392302)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_18_p13 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 20586150 22877984) (.lf 20586150 22877984)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_18_p14 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208812477779350112921655967744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9340854 9340854) (.lf 9925389 10986745)) (.spT (.lf 9325685 9325685) (.lf 9915734 10977090))) (.lf 12052442 13350392)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_18_p15 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208812477779350112921655967744, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9310580 9310580) (.lf 9904669 10958000)) (.spT (.lf 9295538 9295538) (.lf 9885305 10948318))) (.lf 12028786 13326737)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_18_p16 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 20525942 22808331) (.lf 20525942 22808331)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_18_p17 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208822149185907029955053617152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9280560 9280560) (.lf 9869053 10926831)) (.spT (.lf 9265643 9265643) (.lf 9859434 10917212))) (.lf 14918306 14918306)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_18_p18 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208822149185907029955053617152, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9250788 9250788) (.lf 9849871 10896667)) (.spT (.lf 9235996 9235996) (.lf 9830690 10877485))) (.lf 14891294 14891294)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_18_p19 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19434476 19434476) (.lf 20549531 22804501)) (.spT (.lf 19409622 19409622) (.lf 20529483 22784452))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_18 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10271585 11374735) (.lf 12403423 13748828)) (.spT (.spC (.lf 10241492 11345352) (.lf 10241492 11345352)) (.lf 12367085 13712490))) (.lf 20910483 23193640)) (.spT (.spC (.spT (.spC (.lf 10217778 11311896) (.lf 10207799 11306907)) (.lf 12338448 13673552)) (.spT (.spC (.lf 10192905 11239530) (.lf 10192905 11239530)) (.lf 12308413 13643517))) (.lf 20849341 23114966))) (.spC (.spT (.spC (.spT (.spC (.lf 10172992 11217170) (.spT (.lf 9576296 9576296) (.lf 10143188 11237039))) (.lf 12284367 13616461)) (.spT (.spC (.spT (.lf 9560123 9560123) (.lf 10133341 11217983)) (.spT (.lf 9544020 9544020) (.lf 10113530 11208077))) (.lf 12248448 13580541))) (.lf 20778188 23042290)) (.spT (.spC (.spT (.spC (.spT (.lf 9527987 9527987) (.lf 10100284 11187319)) (.spT (.lf 9512023 9512023) (.lf 10085532 11172566))) (.lf 12218577 13544255)) (.spT (.spC (.spT (.lf 9496127 9496127) (.lf 10070742 11152276)) (.spT (.lf 9480300 9480300) (.lf 10056018 11137553))) (.lf 12194712 13514425))) (.spC (.lf 20707272 23026087) (.lf 20707272 23026087))))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9464541 9464541) (.lf 10043536 11123827)) (.spT (.lf 9448848 9448848) (.lf 10028909 11104325))) (.lf 12172227 13481713)) (.spT (.spC (.spT (.lf 9433223 9433223) (.lf 10013239 11090560)) (.spT (.lf 9417664 9417664) (.lf 9998585 11071022))) (.lf 12136911 13446397))) (.spC (.lf 20646549 22947888) (.lf 20646549 22947888))) (.spT (.spC (.spT (.spC (.spT (.lf 9402172 9402172) (.lf 9983743 11060198)) (.spT (.lf 9386745 9386745) (.lf 9974041 11040794))) (.lf 12111520 13416027)) (.spT (.spC (.spT (.lf 9371383 9371383) (.lf 9954503 11021722)) (.spT (.lf 9356086 9356086) (.lf 9944820 11012038))) (.lf 12087795 13392302))) (.spC (.lf 20586150 22877984) (.lf 20586150 22877984)))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9340854 9340854) (.lf 9925389 10986745)) (.spT (.lf 9325685 9325685) (.lf 9915734 10977090))) (.lf 12052442 13350392)) (.spT (.spC (.spT (.lf 9310580 9310580) (.lf 9904669 10958000)) (.spT (.lf 9295538 9295538) (.lf 9885305 10948318))) (.lf 12028786 13326737))) (.spC (.lf 20525942 22808331) (.lf 20525942 22808331))) (.spT (.spC (.spT (.spC (.spT (.lf 9280560 9280560) (.lf 9869053 10926831)) (.spT (.lf 9265643 9265643) (.lf 9859434 10917212))) (.lf 14918306 14918306)) (.spT (.spC (.spT (.lf 9250788 9250788) (.lf 9849871 10896667)) (.spT (.lf 9235996 9235996) (.lf 9830690 10877485))) (.lf 14891294 14891294))) (.spC (.spT (.lf 19434476 19434476) (.lf 20549531 22804501)) (.spT (.lf 19409622 19409622) (.lf 20529483 22784452))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩) (by decide +kernel) c4_B1b_sub_18_p0 c4_B1b_sub_18_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208773792153122444788065370112, 0, true⟩) (by decide +kernel) c4_B1b_sub_18_p2 c4_B1b_sub_18_p3) c4_B1b_sub_18_p4) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208783463559679361821463019520, 0, true⟩) (by decide +kernel) c4_B1b_sub_18_p5 c4_B1b_sub_18_p6) c4_B1b_sub_18_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208793134966236278854860668928, 0, true⟩) (by decide +kernel) c4_B1b_sub_18_p8 c4_B1b_sub_18_p9) c4_B1b_sub_18_p10) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208802806372793195888258318336, 0, true⟩) (by decide +kernel) c4_B1b_sub_18_p11 c4_B1b_sub_18_p12) c4_B1b_sub_18_p13)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208812477779350112921655967744, 0, true⟩) (by decide +kernel) c4_B1b_sub_18_p14 c4_B1b_sub_18_p15) c4_B1b_sub_18_p16) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208822149185907029955053617152, 0, true⟩) (by decide +kernel) c4_B1b_sub_18_p17 c4_B1b_sub_18_p18) c4_B1b_sub_18_p19))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12075031 12075031) (.lf 13514199 15028384)) (.spT (.lf 12030123 12030123) (.lf 13474588 14982170))) (.lf 23088435 23088435)) (.spT (.spC (.spT (.lf 11985681 11985681) (.lf 13438579 14944021)) (.spT (.lf 11941697 11941697) (.lf 13392780 14891679))) (.lf 23011117 23011117))) (.spC (.spT (.spC (.spT (.lf 11898166 11898166) (.lf 13353746 14848437)) (.spT (.lf 11855080 11855080) (.lf 13321192 14802861))) (.lf 22935585 22935585)) (.spT (.spC (.spT (.lf 11812432 11812432) (.lf 13278637 14761841)) (.spT (.lf 11770215 11770215) (.lf 13239923 14723128))) (.lf 22861785 22861785)))) (.spC (.spC (.spT (.spC (.spT (.lf 11728424 11728424) (.lf 13201156 14669260)) (.spT (.lf 11687051 11687051) (.lf 13162594 14624270))) (.lf 22789662 22789662)) (.spT (.spC (.spT (.lf 11646090 11646090) (.lf 13136886 14582820)) (.spT (.lf 11605536 11605536) (.lf 13085670 14544408))) (.lf 22719166 22719166))) (.spC (.spT (.spC (.spT (.lf 11565382 11565382) (.lf 13053784 14501627)) (.spT (.lf 11525622 11525622) (.lf 13015522 14456988))) (.lf 22650248 22650248)) (.spT (.spC (.spT (.lf 11486251 11486251) (.lf 12980103 14416651)) (.spT (.lf 11447263 11447263) (.lf 12948506 14378734))) (.lf 21391490 23779488))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11408652 11408652) (.lf 12910586 14334447)) (.spT (.lf 11370414 11370414) (.lf 12879112 14296678))) (.lf 21308046 23685940)) (.spT (.spC (.spT (.lf 11332541 11332541) (.lf 12841442 14255032)) (.spT (.lf 11295031 11295031) (.lf 12803820 14211140))) (.lf 21224974 23659248))) (.spC (.spT (.spC (.spT (.lf 10680708 11887835) (.lf 12776922 14183688)) (.spT (.lf 10649447 11751398) (.lf 12739526 14140059))) (.lf 21185682 23568383)) (.spT (.spC (.spT (.lf 10627001 11722925) (.lf 12712674 14106552)) (.spT (.lf 10595928 11692724) (.lf 12675502 14069380))) (.lf 21146488 23510957)))) (.spC (.spC (.spT (.spC (.spT (.lf 10565087 11656488) (.lf 12638609 14026227)) (.spT (.lf 10495179 11630261) (.lf 12613924 13995371))) (.lf 21064348 23427015)) (.spT (.spC (.spT (.lf 10511865 11598153) (.lf 12574941 13955954)) (.spT (.lf 10442329 11565949) (.lf 12550405 13919150))) (.lf 21025257 23378023))) (.spC (.spT (.spC (.spT (.lf 10416884 11540885) (.lf 12519823 13888352)) (.spT (.lf 10391465 11509952) (.lf 12489272 13851691))) (.lf 20975989 23285921)) (.spT (.spC (.spT (.lf 10364333 11476843) (.lf 12456663 13812467)) (.spT (.lf 10290514 11403617) (.lf 12426281 13782085))) (.lf 20914596 23272023)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10271585 11374735) (.lf 12403423 13748828)) (.spT (.spC (.lf 10241492 11345352) (.lf 10241492 11345352)) (.lf 12367085 13712490))) (.lf 20910483 23193640)) (.spT (.spC (.spT (.spC (.lf 10217778 11311896) (.lf 10207799 11306907)) (.lf 12338448 13673552)) (.spT (.spC (.lf 10192905 11239530) (.lf 10192905 11239530)) (.lf 12308413 13643517))) (.lf 20849341 23114966))) (.spC (.spT (.spC (.spT (.spC (.lf 10172992 11217170) (.spT (.lf 9576296 9576296) (.lf 10143188 11237039))) (.lf 12284367 13616461)) (.spT (.spC (.spT (.lf 9560123 9560123) (.lf 10133341 11217983)) (.spT (.lf 9544020 9544020) (.lf 10113530 11208077))) (.lf 12248448 13580541))) (.lf 20778188 23042290)) (.spT (.spC (.spT (.spC (.spT (.lf 9527987 9527987) (.lf 10100284 11187319)) (.spT (.lf 9512023 9512023) (.lf 10085532 11172566))) (.lf 12218577 13544255)) (.spT (.spC (.spT (.lf 9496127 9496127) (.lf 10070742 11152276)) (.spT (.lf 9480300 9480300) (.lf 10056018 11137553))) (.lf 12194712 13514425))) (.spC (.lf 20707272 23026087) (.lf 20707272 23026087))))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9464541 9464541) (.lf 10043536 11123827)) (.spT (.lf 9448848 9448848) (.lf 10028909 11104325))) (.lf 12172227 13481713)) (.spT (.spC (.spT (.lf 9433223 9433223) (.lf 10013239 11090560)) (.spT (.lf 9417664 9417664) (.lf 9998585 11071022))) (.lf 12136911 13446397))) (.spC (.lf 20646549 22947888) (.lf 20646549 22947888))) (.spT (.spC (.spT (.spC (.spT (.lf 9402172 9402172) (.lf 9983743 11060198)) (.spT (.lf 9386745 9386745) (.lf 9974041 11040794))) (.lf 12111520 13416027)) (.spT (.spC (.spT (.lf 9371383 9371383) (.lf 9954503 11021722)) (.spT (.lf 9356086 9356086) (.lf 9944820 11012038))) (.lf 12087795 13392302))) (.spC (.lf 20586150 22877984) (.lf 20586150 22877984)))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9340854 9340854) (.lf 9925389 10986745)) (.spT (.lf 9325685 9325685) (.lf 9915734 10977090))) (.lf 12052442 13350392)) (.spT (.spC (.spT (.lf 9310580 9310580) (.lf 9904669 10958000)) (.spT (.lf 9295538 9295538) (.lf 9885305 10948318))) (.lf 12028786 13326737))) (.spC (.lf 20525942 22808331) (.lf 20525942 22808331))) (.spT (.spC (.spT (.spC (.spT (.lf 9280560 9280560) (.lf 9869053 10926831)) (.spT (.lf 9265643 9265643) (.lf 9859434 10917212))) (.lf 14918306 14918306)) (.spT (.spC (.spT (.lf 9250788 9250788) (.lf 9849871 10896667)) (.spT (.lf 9235996 9235996) (.lf 9830690 10877485))) (.lf 14891294 14891294))) (.spC (.spT (.lf 19434476 19434476) (.lf 20549531 22804501)) (.spT (.lf 19409622 19409622) (.lf 20529483 22784452))))))) = true) :=
  ⟨c4_B1b_sub_17, c4_B1b_sub_18⟩
