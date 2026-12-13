-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P00_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:36:39.947879+00:00
-- url     : https://prove2.me/submissions/d5226788-e39f-438a-b2c6-c9eb3c87c629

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

private theorem c4_B5_sub_16_p0 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9615092 14059084) (.lf 11610677 16961753)) (.spT (.lf 9586895 14005262) (.lf 11576628 16922030))) (.lf 15577167 22780492)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_16_p1 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9551448 13969126) (.lf 11561091 16881979)) (.spT (.lf 9546088 13910128) (.lf 11527352 16836995))) (.lf 15516437 22689397)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_16_p2 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9505046 13870283) (.lf 11504925 16791456)) (.spT (.lf 9481885 13838154) (.lf 11476892 16752209))) (.lf 15471156 22598746)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_16_p3 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9441007 13802602) (.lf 11454493 16710969)) (.spT (.lf 9422568 13724474) (.lf 11432120 16671818))) (.lf 15433421 22530824)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_16_p4 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9399340 13686684) (.lf 11403939 16626763)) (.spT (.lf 9371776 13650716) (.lf 11370496 16582172))) (.lf 15380327 22447659)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_16_p5 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9362669 13617936) (.lf 11359447 16546543)) (.spT (.lf 9335186 13582073) (.lf 11326102 16502084))) (.lf 15335312 22372633)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_16_p6 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9318468 13546030) (.lf 11305818 16460812)) (.spT (.lf 9291326 13521590) (.lf 11272889 16427882))) (.lf 15305476 22297986)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_16_p7 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9238208 13444919) (.lf 11261816 16392347)) (.spT (.lf 9211275 13409734) (.lf 11228983 16348569))) (.lf 15260724 22223398)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_16_p8 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9193373 13379812) (.lf 11207159 16312936)) (.spT (.lf 9175470 13341874) (.lf 11185334 16269286))) (.lf 15216234 22148813)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_16_p9 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9157540 13312339) (.lf 11163477 16234030)) (.spT (.lf 9139689 13279952) (.lf 11141716 16195948))) (.lf 15171699 22074588)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_16_p10 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9121855 13249342) (.lf 11119976 16159648)) (.spT (.lf 9060687 13179096) (.lf 11098258 16127070))) (.lf 15142095 22015381)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_16_p11 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9043033 13145082) (.lf 11076634 16087313)) (.spT (.lf 9025354 13112938) (.lf 11054979 16049417))) (.lf 15097820 21941589)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_16_p12 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9007811 13083966) (.lf 11033491 16014737)) (.spT (.lf 8990184 13051915) (.lf 11011899 15976951))) (.lf 15053731 21868111)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_16_p13 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8972642 13026534) (.lf 10990413 15945862)) (.spT (.lf 8955048 13005321) (.lf 10968863 15918925))) (.lf 15024357 21809365)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_16_p14 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8937643 12922991) (.lf 10947544 15873697)) (.spT (.lf 8877422 12896553) (.lf 10926057 15841466))) (.lf 14980441 21736175)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_16_p15 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8860100 12866063) (.lf 10904738 15805230)) (.spT (.lf 8842676 12839676) (.lf 10883293 15773063))) (.lf 14951211 21677715)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_16 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9615092 14059084) (.lf 11610677 16961753)) (.spT (.lf 9586895 14005262) (.lf 11576628 16922030))) (.lf 15577167 22780492)) (.spT (.spC (.spT (.lf 9551448 13969126) (.lf 11561091 16881979)) (.spT (.lf 9546088 13910128) (.lf 11527352 16836995))) (.lf 15516437 22689397))) (.spC (.spT (.spC (.spT (.lf 9505046 13870283) (.lf 11504925 16791456)) (.spT (.lf 9481885 13838154) (.lf 11476892 16752209))) (.lf 15471156 22598746)) (.spT (.spC (.spT (.lf 9441007 13802602) (.lf 11454493 16710969)) (.spT (.lf 9422568 13724474) (.lf 11432120 16671818))) (.lf 15433421 22530824)))) (.spC (.spC (.spT (.spC (.spT (.lf 9399340 13686684) (.lf 11403939 16626763)) (.spT (.lf 9371776 13650716) (.lf 11370496 16582172))) (.lf 15380327 22447659)) (.spT (.spC (.spT (.lf 9362669 13617936) (.lf 11359447 16546543)) (.spT (.lf 9335186 13582073) (.lf 11326102 16502084))) (.lf 15335312 22372633))) (.spC (.spT (.spC (.spT (.lf 9318468 13546030) (.lf 11305818 16460812)) (.spT (.lf 9291326 13521590) (.lf 11272889 16427882))) (.lf 15305476 22297986)) (.spT (.spC (.spT (.lf 9238208 13444919) (.lf 11261816 16392347)) (.spT (.lf 9211275 13409734) (.lf 11228983 16348569))) (.lf 15260724 22223398))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9193373 13379812) (.lf 11207159 16312936)) (.spT (.lf 9175470 13341874) (.lf 11185334 16269286))) (.lf 15216234 22148813)) (.spT (.spC (.spT (.lf 9157540 13312339) (.lf 11163477 16234030)) (.spT (.lf 9139689 13279952) (.lf 11141716 16195948))) (.lf 15171699 22074588))) (.spC (.spT (.spC (.spT (.lf 9121855 13249342) (.lf 11119976 16159648)) (.spT (.lf 9060687 13179096) (.lf 11098258 16127070))) (.lf 15142095 22015381)) (.spT (.spC (.spT (.lf 9043033 13145082) (.lf 11076634 16087313)) (.spT (.lf 9025354 13112938) (.lf 11054979 16049417))) (.lf 15097820 21941589)))) (.spC (.spC (.spT (.spC (.spT (.lf 9007811 13083966) (.lf 11033491 16014737)) (.spT (.lf 8990184 13051915) (.lf 11011899 15976951))) (.lf 15053731 21868111)) (.spT (.spC (.spT (.lf 8972642 13026534) (.lf 10990413 15945862)) (.spT (.lf 8955048 13005321) (.lf 10968863 15918925))) (.lf 15024357 21809365))) (.spC (.spT (.spC (.spT (.lf 8937643 12922991) (.lf 10947544 15873697)) (.spT (.lf 8877422 12896553) (.lf 10926057 15841466))) (.lf 14980441 21736175)) (.spT (.spC (.spT (.lf 8860100 12866063) (.lf 10904738 15805230)) (.spT (.lf 8842676 12839676) (.lf 10883293 15773063))) (.lf 14951211 21677715)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩) (by decide +kernel) c4_B5_sub_16_p0 c4_B5_sub_16_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩) (by decide +kernel) c4_B5_sub_16_p2 c4_B5_sub_16_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩) (by decide +kernel) c4_B5_sub_16_p4 c4_B5_sub_16_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩) (by decide +kernel) c4_B5_sub_16_p6 c4_B5_sub_16_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩) (by decide +kernel) c4_B5_sub_16_p8 c4_B5_sub_16_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩) (by decide +kernel) c4_B5_sub_16_p10 c4_B5_sub_16_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩) (by decide +kernel) c4_B5_sub_16_p12 c4_B5_sub_16_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩) (by decide +kernel) c4_B5_sub_16_p14 c4_B5_sub_16_p15))))

private theorem c4_B5_sub_17_p0 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 34394785 52299412) (.lf 34394785 52299412)) (.spC (.lf 33960676 51397801) (.lf 33960676 51397801))) (.spC (.spC (.lf 33532756 50573806) (.lf 33532756 50573806)) (.spC (.lf 33173942 49888799) (.lf 33173942 49888799)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_17_p1 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 32856651 49252733) (.lf 32856651 49252733)) (.spC (.lf 32568716 48644869) (.lf 32568716 48644869))) (.spC (.spC (.lf 32348231 48171412) (.lf 32348231 48171412)) (.spC (.lf 32159244 47730443) (.lf 32159244 47730443)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_17_p2 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 31952361 47315187) (.lf 31952361 47315187)) (.spC (.lf 31796799 46941839) (.lf 31796799 46941839))) (.spC (.spC (.lf 31672954 46632891) (.lf 31672954 46632891)) (.spC (.lf 31518903 46293978) (.lf 31518903 46293978)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_17_p3 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 31396436 46034323) (.lf 31396436 46034323)) (.spC (.lf 31304544 45773962) (.lf 31304544 45773962))) (.spC (.spC (.lf 31228414 45545454) (.lf 31228414 45545454)) (.spC (.lf 31152284 45347516) (.lf 31152284 45347516)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_17 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 34394785 52299412) (.lf 34394785 52299412)) (.spC (.lf 33960676 51397801) (.lf 33960676 51397801))) (.spC (.spC (.lf 33532756 50573806) (.lf 33532756 50573806)) (.spC (.lf 33173942 49888799) (.lf 33173942 49888799)))) (.spC (.spC (.spC (.lf 32856651 49252733) (.lf 32856651 49252733)) (.spC (.lf 32568716 48644869) (.lf 32568716 48644869))) (.spC (.spC (.lf 32348231 48171412) (.lf 32348231 48171412)) (.spC (.lf 32159244 47730443) (.lf 32159244 47730443))))) (.spC (.spC (.spC (.spC (.lf 31952361 47315187) (.lf 31952361 47315187)) (.spC (.lf 31796799 46941839) (.lf 31796799 46941839))) (.spC (.spC (.lf 31672954 46632891) (.lf 31672954 46632891)) (.spC (.lf 31518903 46293978) (.lf 31518903 46293978)))) (.spC (.spC (.spC (.lf 31396436 46034323) (.lf 31396436 46034323)) (.spC (.lf 31304544 45773962) (.lf 31304544 45773962))) (.spC (.spC (.lf 31228414 45545454) (.lf 31228414 45545454)) (.spC (.lf 31152284 45347516) (.lf 31152284 45347516)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B5_sub_17_p0 c4_B5_sub_17_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) c4_B5_sub_17_p2 c4_B5_sub_17_p3))

private theorem c4_B5_sub_18_p0 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 56593368 86398391) (.lf 56593368 86398391)) (.spC (.lf 56289992 85598582) (.lf 56289992 85598582))) (.spC (.spC (.lf 55988973 84859074) (.lf 55988973 84859074)) (.spC (.lf 55770692 84258802) (.lf 55770692 84258802)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_18_p1 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 55608830 83716946) (.lf 55608830 83716946)) (.spC (.lf 55500430 83229149) (.lf 55500430 83229149))) (.spC (.spC (.lf 55392031 82823603) (.lf 55392031 82823603)) (.spC (.lf 55311049 82472679) (.lf 55311049 82472679)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_18_p2 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 55232708 82155603) (.lf 55232708 82155603)) (.spC (.lf 55205739 81858943) (.lf 55205739 81858943))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_18_p3 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59390309 59390309) (.lf 55205752 81697286)) (.spT (.lf 59320436 59320436) (.lf 55178796 81589463))) (.spC (.spT (.lf 59256065 59256065) (.lf 55178796 81481613)) (.spT (.lf 59196871 59196871) (.lf 55178796 81373842)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_18_p4 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59142548 59142548) (.lf 55205699 81293395)) (.spT (.lf 59092817 59092817) (.lf 55205699 81212566))) (.spC (.spT (.lf 59047418 59047418) (.lf 55205726 81131633)) (.spT (.lf 59006106 59006106) (.lf 55232695 81050726)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_18_p5 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58968658 58968658) (.lf 55259638 80996840)) (.spT (.lf 58934862 58934862) (.lf 55259638 80915893))) (.spC (.spT (.lf 58904524 58904524) (.lf 55286633 80861889)) (.spT (.lf 58877460 58877460) (.lf 55313628 80807898)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_18 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 56593368 86398391) (.lf 56593368 86398391)) (.spC (.lf 56289992 85598582) (.lf 56289992 85598582))) (.spC (.spC (.lf 55988973 84859074) (.lf 55988973 84859074)) (.spC (.lf 55770692 84258802) (.lf 55770692 84258802)))) (.spC (.spC (.spC (.lf 55608830 83716946) (.lf 55608830 83716946)) (.spC (.lf 55500430 83229149) (.lf 55500430 83229149))) (.spC (.spC (.lf 55392031 82823603) (.lf 55392031 82823603)) (.spC (.lf 55311049 82472679) (.lf 55311049 82472679))))) (.spC (.spC (.spC (.spC (.lf 55232708 82155603) (.lf 55232708 82155603)) (.spC (.lf 55205739 81858943) (.lf 55205739 81858943))) (.spC (.spC (.spT (.lf 59390309 59390309) (.lf 55205752 81697286)) (.spT (.lf 59320436 59320436) (.lf 55178796 81589463))) (.spC (.spT (.lf 59256065 59256065) (.lf 55178796 81481613)) (.spT (.lf 59196871 59196871) (.lf 55178796 81373842))))) (.spC (.spC (.spC (.spT (.lf 59142548 59142548) (.lf 55205699 81293395)) (.spT (.lf 59092817 59092817) (.lf 55205699 81212566))) (.spC (.spT (.lf 59047418 59047418) (.lf 55205726 81131633)) (.spT (.lf 59006106 59006106) (.lf 55232695 81050726)))) (.spC (.spC (.spT (.lf 58968658 58968658) (.lf 55259638 80996840)) (.spT (.lf 58934862 58934862) (.lf 55259638 80915893))) (.spC (.spT (.lf 58904524 58904524) (.lf 55286633 80861889)) (.spT (.lf 58877460 58877460) (.lf 55313628 80807898))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B5_sub_18_p0 c4_B5_sub_18_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) c4_B5_sub_18_p2 c4_B5_sub_18_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) c4_B5_sub_18_p4 c4_B5_sub_18_p5)))

private theorem c4_B5_sub_19_p0 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 85796494 132364938) (.lf 100751846 155191528)) (.spT (.lf 85754622 131687682) (.lf 100702675 154503131))) (.spC (.spT (.lf 85754622 131146798) (.lf 100702675 153962248)) (.spT (.lf 85838366 130681976) (.lf 100801017 153519707)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_19_p1 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 85922111 130315208) (.lf 100899360 153175219)) (.spT (.lf 86006019 129948013) (.lf 100997894 152830349))) (.spC (.spT (.lf 86173836 129706199) (.lf 101194963 152633183)) (.spT (.lf 86300191 129524202) (.lf 101343343 152484804)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_19_p2 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 86467941 129326147) (.lf 101540334 152331379)) (.spT (.lf 86281742 128822635) (.lf 101788599 152281726))) (.spC (.spT (.lf 86450282 128677214) (.lf 101987429 152182129)) (.spT (.lf 86661652 128619744) (.lf 102236787 152182129)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_19_p3 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 86872551 128562063) (.lf 102485590 152181788)) (.spT (.lf 87127309 128542887) (.lf 102786134 152231879))) (.spC (.spT (.lf 87297647 128496280) (.lf 102987085 152231585)) (.spT (.lf 87553902 128527377) (.lf 103289396 152332355)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_19 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 85796494 132364938) (.lf 100751846 155191528)) (.spT (.lf 85754622 131687682) (.lf 100702675 154503131))) (.spC (.spT (.lf 85754622 131146798) (.lf 100702675 153962248)) (.spT (.lf 85838366 130681976) (.lf 100801017 153519707)))) (.spC (.spC (.spT (.lf 85922111 130315208) (.lf 100899360 153175219)) (.spT (.lf 86006019 129948013) (.lf 100997894 152830349))) (.spC (.spT (.lf 86173836 129706199) (.lf 101194963 152633183)) (.spT (.lf 86300191 129524202) (.lf 101343343 152484804))))) (.spC (.spC (.spC (.spT (.lf 86467941 129326147) (.lf 101540334 152331379)) (.spT (.lf 86281742 128822635) (.lf 101788599 152281726))) (.spC (.spT (.lf 86450282 128677214) (.lf 101987429 152182129)) (.spT (.lf 86661652 128619744) (.lf 102236787 152182129)))) (.spC (.spC (.spT (.lf 86872551 128562063) (.lf 102485590 152181788)) (.spT (.lf 87127309 128542887) (.lf 102786134 152231879))) (.spC (.spT (.lf 87297647 128496280) (.lf 102987085 152231585)) (.spT (.lf 87553902 128527377) (.lf 103289396 152332355)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B5_sub_19_p0 c4_B5_sub_19_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) c4_B5_sub_19_p2 c4_B5_sub_19_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9615092 14059084) (.lf 11610677 16961753)) (.spT (.lf 9586895 14005262) (.lf 11576628 16922030))) (.lf 15577167 22780492)) (.spT (.spC (.spT (.lf 9551448 13969126) (.lf 11561091 16881979)) (.spT (.lf 9546088 13910128) (.lf 11527352 16836995))) (.lf 15516437 22689397))) (.spC (.spT (.spC (.spT (.lf 9505046 13870283) (.lf 11504925 16791456)) (.spT (.lf 9481885 13838154) (.lf 11476892 16752209))) (.lf 15471156 22598746)) (.spT (.spC (.spT (.lf 9441007 13802602) (.lf 11454493 16710969)) (.spT (.lf 9422568 13724474) (.lf 11432120 16671818))) (.lf 15433421 22530824)))) (.spC (.spC (.spT (.spC (.spT (.lf 9399340 13686684) (.lf 11403939 16626763)) (.spT (.lf 9371776 13650716) (.lf 11370496 16582172))) (.lf 15380327 22447659)) (.spT (.spC (.spT (.lf 9362669 13617936) (.lf 11359447 16546543)) (.spT (.lf 9335186 13582073) (.lf 11326102 16502084))) (.lf 15335312 22372633))) (.spC (.spT (.spC (.spT (.lf 9318468 13546030) (.lf 11305818 16460812)) (.spT (.lf 9291326 13521590) (.lf 11272889 16427882))) (.lf 15305476 22297986)) (.spT (.spC (.spT (.lf 9238208 13444919) (.lf 11261816 16392347)) (.spT (.lf 9211275 13409734) (.lf 11228983 16348569))) (.lf 15260724 22223398))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9193373 13379812) (.lf 11207159 16312936)) (.spT (.lf 9175470 13341874) (.lf 11185334 16269286))) (.lf 15216234 22148813)) (.spT (.spC (.spT (.lf 9157540 13312339) (.lf 11163477 16234030)) (.spT (.lf 9139689 13279952) (.lf 11141716 16195948))) (.lf 15171699 22074588))) (.spC (.spT (.spC (.spT (.lf 9121855 13249342) (.lf 11119976 16159648)) (.spT (.lf 9060687 13179096) (.lf 11098258 16127070))) (.lf 15142095 22015381)) (.spT (.spC (.spT (.lf 9043033 13145082) (.lf 11076634 16087313)) (.spT (.lf 9025354 13112938) (.lf 11054979 16049417))) (.lf 15097820 21941589)))) (.spC (.spC (.spT (.spC (.spT (.lf 9007811 13083966) (.lf 11033491 16014737)) (.spT (.lf 8990184 13051915) (.lf 11011899 15976951))) (.lf 15053731 21868111)) (.spT (.spC (.spT (.lf 8972642 13026534) (.lf 10990413 15945862)) (.spT (.lf 8955048 13005321) (.lf 10968863 15918925))) (.lf 15024357 21809365))) (.spC (.spT (.spC (.spT (.lf 8937643 12922991) (.lf 10947544 15873697)) (.spT (.lf 8877422 12896553) (.lf 10926057 15841466))) (.lf 14980441 21736175)) (.spT (.spC (.spT (.lf 8860100 12866063) (.lf 10904738 15805230)) (.spT (.lf 8842676 12839676) (.lf 10883293 15773063))) (.lf 14951211 21677715)))))) = true) ∧
    (evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 34394785 52299412) (.lf 34394785 52299412)) (.spC (.lf 33960676 51397801) (.lf 33960676 51397801))) (.spC (.spC (.lf 33532756 50573806) (.lf 33532756 50573806)) (.spC (.lf 33173942 49888799) (.lf 33173942 49888799)))) (.spC (.spC (.spC (.lf 32856651 49252733) (.lf 32856651 49252733)) (.spC (.lf 32568716 48644869) (.lf 32568716 48644869))) (.spC (.spC (.lf 32348231 48171412) (.lf 32348231 48171412)) (.spC (.lf 32159244 47730443) (.lf 32159244 47730443))))) (.spC (.spC (.spC (.spC (.lf 31952361 47315187) (.lf 31952361 47315187)) (.spC (.lf 31796799 46941839) (.lf 31796799 46941839))) (.spC (.spC (.lf 31672954 46632891) (.lf 31672954 46632891)) (.spC (.lf 31518903 46293978) (.lf 31518903 46293978)))) (.spC (.spC (.spC (.lf 31396436 46034323) (.lf 31396436 46034323)) (.spC (.lf 31304544 45773962) (.lf 31304544 45773962))) (.spC (.spC (.lf 31228414 45545454) (.lf 31228414 45545454)) (.spC (.lf 31152284 45347516) (.lf 31152284 45347516)))))) = true) ∧
    (evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 56593368 86398391) (.lf 56593368 86398391)) (.spC (.lf 56289992 85598582) (.lf 56289992 85598582))) (.spC (.spC (.lf 55988973 84859074) (.lf 55988973 84859074)) (.spC (.lf 55770692 84258802) (.lf 55770692 84258802)))) (.spC (.spC (.spC (.lf 55608830 83716946) (.lf 55608830 83716946)) (.spC (.lf 55500430 83229149) (.lf 55500430 83229149))) (.spC (.spC (.lf 55392031 82823603) (.lf 55392031 82823603)) (.spC (.lf 55311049 82472679) (.lf 55311049 82472679))))) (.spC (.spC (.spC (.spC (.lf 55232708 82155603) (.lf 55232708 82155603)) (.spC (.lf 55205739 81858943) (.lf 55205739 81858943))) (.spC (.spC (.spT (.lf 59390309 59390309) (.lf 55205752 81697286)) (.spT (.lf 59320436 59320436) (.lf 55178796 81589463))) (.spC (.spT (.lf 59256065 59256065) (.lf 55178796 81481613)) (.spT (.lf 59196871 59196871) (.lf 55178796 81373842))))) (.spC (.spC (.spC (.spT (.lf 59142548 59142548) (.lf 55205699 81293395)) (.spT (.lf 59092817 59092817) (.lf 55205699 81212566))) (.spC (.spT (.lf 59047418 59047418) (.lf 55205726 81131633)) (.spT (.lf 59006106 59006106) (.lf 55232695 81050726)))) (.spC (.spC (.spT (.lf 58968658 58968658) (.lf 55259638 80996840)) (.spT (.lf 58934862 58934862) (.lf 55259638 80915893))) (.spC (.spT (.lf 58904524 58904524) (.lf 55286633 80861889)) (.spT (.lf 58877460 58877460) (.lf 55313628 80807898))))))) = true) ∧
    (evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 85796494 132364938) (.lf 100751846 155191528)) (.spT (.lf 85754622 131687682) (.lf 100702675 154503131))) (.spC (.spT (.lf 85754622 131146798) (.lf 100702675 153962248)) (.spT (.lf 85838366 130681976) (.lf 100801017 153519707)))) (.spC (.spC (.spT (.lf 85922111 130315208) (.lf 100899360 153175219)) (.spT (.lf 86006019 129948013) (.lf 100997894 152830349))) (.spC (.spT (.lf 86173836 129706199) (.lf 101194963 152633183)) (.spT (.lf 86300191 129524202) (.lf 101343343 152484804))))) (.spC (.spC (.spC (.spT (.lf 86467941 129326147) (.lf 101540334 152331379)) (.spT (.lf 86281742 128822635) (.lf 101788599 152281726))) (.spC (.spT (.lf 86450282 128677214) (.lf 101987429 152182129)) (.spT (.lf 86661652 128619744) (.lf 102236787 152182129)))) (.spC (.spC (.spT (.lf 86872551 128562063) (.lf 102485590 152181788)) (.spT (.lf 87127309 128542887) (.lf 102786134 152231879))) (.spC (.spT (.lf 87297647 128496280) (.lf 102987085 152231585)) (.spT (.lf 87553902 128527377) (.lf 103289396 152332355)))))) = true) :=
  ⟨c4_B5_sub_16, c4_B5_sub_17, c4_B5_sub_18, c4_B5_sub_19⟩
