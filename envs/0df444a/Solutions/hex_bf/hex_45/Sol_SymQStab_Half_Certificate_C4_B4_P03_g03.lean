-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P03_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:52:07.36864+00:00
-- url     : https://prove2.me/submissions/bbe84f0e-0b78-487d-a706-ddeb1d3198d0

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

private theorem c4_B4_sub_72_p0 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13770118 16209551) (.lf 16244932 19128562)) (.spT (.lf 13756671 16188605) (.lf 16229068 19104766))) (.lf 26190809 30787609)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_72_p1 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13743243 16171620) (.lf 16213227 19084934)) (.spT (.lf 13729809 16142770) (.lf 16197378 19053236))) (.lf 26165244 30740525)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_72_p2 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13719816 16124354) (.lf 16185590 19032702)) (.spT (.lf 13643307 16032530) (.lf 16169845 19001212))) (.lf 26126897 30690590)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_72_p3 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13689624 16065140) (.lf 16149971 18967088)) (.spT (.lf 13613205 15989153) (.lf 16134169 18951286))) (.lf 26171222 30702730)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_72_p4 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13596791 15969537) (.lf 16114715 18928098)) (.spT (.lf 13583539 15941008) (.lf 16099009 18896686))) (.lf 26145676 30655748)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_72_p5 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13576883 15921623) (.lf 16091121 18875852)) (.spT (.lf 13563651 15908819) (.lf 16075438 18860169))) (.lf 26107396 30605955)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_72_p6 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13546702 15887582) (.lf 16055351 18835244)) (.spT (.lf 13546702 15856407) (.lf 16055351 18804069))) (.lf 26081950 30620845)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_72_p7 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13526878 15859375) (.lf 16031855 18802724)) (.spT (.lf 13526878 15828245) (.lf 16031855 18771594))) (.lf 26125938 30571077)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_72_p8 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13500682 15799012) (.lf 16000808 18736661)) (.spT (.lf 13487562 15786317) (.lf 15985258 18721111))) (.lf 26100684 30524739)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_72_p9 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13474397 15761684) (.lf 15969655 18693613)) (.spT (.lf 13461289 15741234) (.lf 15954121 18670311))) (.lf 26075208 30477952)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_72_p10 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13454665 15715589) (.lf 15946270 18643224)) (.spT (.lf 13441577 15702925) (.lf 15930758 18627713))) (.lf 26037024 30418063)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_72_p11 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13428457 15686112) (.lf 15915208 18608045)) (.spT (.lf 13415381 15657964) (.lf 15899711 18577051))) (.lf 26011610 30371390)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_72_p12 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13402322 15641226) (.lf 15884233 18557472)) (.spT (.lf 13333773 15565148) (.lf 15876493 18541990))) (.lf 25986288 30324848)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_72_p13 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13320764 15540722) (.lf 15861003 18514660)) (.spT (.lf 13307775 15520422) (.lf 15845537 18491460))) (.lf 25960935 30278288)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_72_p14 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13294779 15506638) (.lf 15830063 18474774)) (.spT (.lf 13281809 15478646) (.lf 15814619 18443887))) (.lf 25922931 30228904)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_72_p15 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13275323 15468272) (.lf 15806897 18432065)) (.spT (.lf 13268844 15446575) (.lf 15799182 18408921))) (.lf 25897628 30182436)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_72 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13770118 16209551) (.lf 16244932 19128562)) (.spT (.lf 13756671 16188605) (.lf 16229068 19104766))) (.lf 26190809 30787609)) (.spT (.spC (.spT (.lf 13743243 16171620) (.lf 16213227 19084934)) (.spT (.lf 13729809 16142770) (.lf 16197378 19053236))) (.lf 26165244 30740525))) (.spC (.spT (.spC (.spT (.lf 13719816 16124354) (.lf 16185590 19032702)) (.spT (.lf 13643307 16032530) (.lf 16169845 19001212))) (.lf 26126897 30690590)) (.spT (.spC (.spT (.lf 13689624 16065140) (.lf 16149971 18967088)) (.spT (.lf 13613205 15989153) (.lf 16134169 18951286))) (.lf 26171222 30702730)))) (.spC (.spC (.spT (.spC (.spT (.lf 13596791 15969537) (.lf 16114715 18928098)) (.spT (.lf 13583539 15941008) (.lf 16099009 18896686))) (.lf 26145676 30655748)) (.spT (.spC (.spT (.lf 13576883 15921623) (.lf 16091121 18875852)) (.spT (.lf 13563651 15908819) (.lf 16075438 18860169))) (.lf 26107396 30605955))) (.spC (.spT (.spC (.spT (.lf 13546702 15887582) (.lf 16055351 18835244)) (.spT (.lf 13546702 15856407) (.lf 16055351 18804069))) (.lf 26081950 30620845)) (.spT (.spC (.spT (.lf 13526878 15859375) (.lf 16031855 18802724)) (.spT (.lf 13526878 15828245) (.lf 16031855 18771594))) (.lf 26125938 30571077))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13500682 15799012) (.lf 16000808 18736661)) (.spT (.lf 13487562 15786317) (.lf 15985258 18721111))) (.lf 26100684 30524739)) (.spT (.spC (.spT (.lf 13474397 15761684) (.lf 15969655 18693613)) (.spT (.lf 13461289 15741234) (.lf 15954121 18670311))) (.lf 26075208 30477952))) (.spC (.spT (.spC (.spT (.lf 13454665 15715589) (.lf 15946270 18643224)) (.spT (.lf 13441577 15702925) (.lf 15930758 18627713))) (.lf 26037024 30418063)) (.spT (.spC (.spT (.lf 13428457 15686112) (.lf 15915208 18608045)) (.spT (.lf 13415381 15657964) (.lf 15899711 18577051))) (.lf 26011610 30371390)))) (.spC (.spC (.spT (.spC (.spT (.lf 13402322 15641226) (.lf 15884233 18557472)) (.spT (.lf 13333773 15565148) (.lf 15876493 18541990))) (.lf 25986288 30324848)) (.spT (.spC (.spT (.lf 13320764 15540722) (.lf 15861003 18514660)) (.spT (.lf 13307775 15520422) (.lf 15845537 18491460))) (.lf 25960935 30278288))) (.spC (.spT (.spC (.spT (.lf 13294779 15506638) (.lf 15830063 18474774)) (.spT (.lf 13281809 15478646) (.lf 15814619 18443887))) (.lf 25922931 30228904)) (.spT (.spC (.spT (.lf 13275323 15468272) (.lf 15806897 18432065)) (.spT (.lf 13268844 15446575) (.lf 15799182 18408921))) (.lf 25897628 30182436)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) c4_B4_sub_72_p0 c4_B4_sub_72_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) c4_B4_sub_72_p2 c4_B4_sub_72_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) c4_B4_sub_72_p4 c4_B4_sub_72_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) c4_B4_sub_72_p6 c4_B4_sub_72_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) c4_B4_sub_72_p8 c4_B4_sub_72_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) c4_B4_sub_72_p10 c4_B4_sub_72_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) c4_B4_sub_72_p12 c4_B4_sub_72_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) c4_B4_sub_72_p14 c4_B4_sub_72_p15))))

private theorem c4_B4_sub_73_p0 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43198896 43198896) (.lf 42697227 52203541)) (.spT (.lf 43108428 43108428) (.lf 42634743 52099402))) (.spC (.spT (.lf 43019890 43019890) (.lf 42593087 51974526)) (.spT (.lf 42933242 42933242) (.lf 42509979 51849863)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_73_p1 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42848442 42848442) (.lf 42468221 51745652)) (.spT (.lf 42765450 42765450) (.lf 42406042 51621294))) (.spC (.spT (.lf 42684229 42684229) (.lf 42344045 51517966)) (.spT (.lf 42604741 42604741) (.lf 42302714 51414637)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_73_p2 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42526951 42526951) (.lf 42240674 51331121)) (.spT (.lf 42450823 42450823) (.lf 42199463 51207489))) (.spC (.spT (.lf 42376324 42376324) (.lf 42137688 51104544)) (.spT (.lf 42303420 42303420) (.lf 42096558 51022284)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_73_p3 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42232079 42232079) (.lf 42055106 50919017)) (.spT (.lf 42162271 42162271) (.lf 42014057 50816393))) (.spC (.spT (.lf 42093964 42093964) (.lf 41973128 50734574)) (.spT (.lf 42027129 42027129) (.lf 41932158 50652636)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_73_p4 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41961738 41961738) (.lf 41873688 50554304)) (.spT (.lf 41897763 41897763) (.lf 41853252 50472560))) (.spC (.spT (.lf 41835176 41835176) (.lf 41812380 50390835)) (.spT (.lf 41773951 41773951) (.lf 41771567 50309210)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_73_p5 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41714063 41714063) (.lf 41710428 50207278)) (.spT (.lf 41655486 41655486) (.lf 41690062 50125812))) (.spC (.spT (.lf 41598196 41598196) (.lf 41669725 50064793)) (.spT (.lf 41542170 41542170) (.lf 41629052 49983446)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_73_p6 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41487383 41487383) (.lf 41588477 49902178)) (.spT (.lf 41433815 41433815) (.lf 41568180 49841287))) (.spC (.spT (.lf 41381442 41381442) (.lf 41527586 49760109)) (.spT (.lf 41330243 41330243) (.lf 41507319 49679040)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_73_p7 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41280198 41280198) (.lf 41486992 49618119)) (.spT (.lf 41231286 41231286) (.lf 41466745 49557377))) (.spC (.spT (.lf 41183488 41183488) (.lf 41426280 49476496)) (.spT (.lf 41136784 41136784) (.lf 41406062 49415842)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_73 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43198896 43198896) (.lf 42697227 52203541)) (.spT (.lf 43108428 43108428) (.lf 42634743 52099402))) (.spC (.spT (.lf 43019890 43019890) (.lf 42593087 51974526)) (.spT (.lf 42933242 42933242) (.lf 42509979 51849863)))) (.spC (.spC (.spT (.lf 42848442 42848442) (.lf 42468221 51745652)) (.spT (.lf 42765450 42765450) (.lf 42406042 51621294))) (.spC (.spT (.lf 42684229 42684229) (.lf 42344045 51517966)) (.spT (.lf 42604741 42604741) (.lf 42302714 51414637))))) (.spC (.spC (.spC (.spT (.lf 42526951 42526951) (.lf 42240674 51331121)) (.spT (.lf 42450823 42450823) (.lf 42199463 51207489))) (.spC (.spT (.lf 42376324 42376324) (.lf 42137688 51104544)) (.spT (.lf 42303420 42303420) (.lf 42096558 51022284)))) (.spC (.spC (.spT (.lf 42232079 42232079) (.lf 42055106 50919017)) (.spT (.lf 42162271 42162271) (.lf 42014057 50816393))) (.spC (.spT (.lf 42093964 42093964) (.lf 41973128 50734574)) (.spT (.lf 42027129 42027129) (.lf 41932158 50652636)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41961738 41961738) (.lf 41873688 50554304)) (.spT (.lf 41897763 41897763) (.lf 41853252 50472560))) (.spC (.spT (.lf 41835176 41835176) (.lf 41812380 50390835)) (.spT (.lf 41773951 41773951) (.lf 41771567 50309210)))) (.spC (.spC (.spT (.lf 41714063 41714063) (.lf 41710428 50207278)) (.spT (.lf 41655486 41655486) (.lf 41690062 50125812))) (.spC (.spT (.lf 41598196 41598196) (.lf 41669725 50064793)) (.spT (.lf 41542170 41542170) (.lf 41629052 49983446))))) (.spC (.spC (.spC (.spT (.lf 41487383 41487383) (.lf 41588477 49902178)) (.spT (.lf 41433815 41433815) (.lf 41568180 49841287))) (.spC (.spT (.lf 41381442 41381442) (.lf 41527586 49760109)) (.spT (.lf 41330243 41330243) (.lf 41507319 49679040)))) (.spC (.spC (.spT (.lf 41280198 41280198) (.lf 41486992 49618119)) (.spT (.lf 41231286 41231286) (.lf 41466745 49557377))) (.spC (.spT (.lf 41183488 41183488) (.lf 41426280 49476496)) (.spT (.lf 41136784 41136784) (.lf 41406062 49415842))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) c4_B4_sub_73_p0 c4_B4_sub_73_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) c4_B4_sub_73_p2 c4_B4_sub_73_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) c4_B4_sub_73_p4 c4_B4_sub_73_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) c4_B4_sub_73_p6 c4_B4_sub_73_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13770118 16209551) (.lf 16244932 19128562)) (.spT (.lf 13756671 16188605) (.lf 16229068 19104766))) (.lf 26190809 30787609)) (.spT (.spC (.spT (.lf 13743243 16171620) (.lf 16213227 19084934)) (.spT (.lf 13729809 16142770) (.lf 16197378 19053236))) (.lf 26165244 30740525))) (.spC (.spT (.spC (.spT (.lf 13719816 16124354) (.lf 16185590 19032702)) (.spT (.lf 13643307 16032530) (.lf 16169845 19001212))) (.lf 26126897 30690590)) (.spT (.spC (.spT (.lf 13689624 16065140) (.lf 16149971 18967088)) (.spT (.lf 13613205 15989153) (.lf 16134169 18951286))) (.lf 26171222 30702730)))) (.spC (.spC (.spT (.spC (.spT (.lf 13596791 15969537) (.lf 16114715 18928098)) (.spT (.lf 13583539 15941008) (.lf 16099009 18896686))) (.lf 26145676 30655748)) (.spT (.spC (.spT (.lf 13576883 15921623) (.lf 16091121 18875852)) (.spT (.lf 13563651 15908819) (.lf 16075438 18860169))) (.lf 26107396 30605955))) (.spC (.spT (.spC (.spT (.lf 13546702 15887582) (.lf 16055351 18835244)) (.spT (.lf 13546702 15856407) (.lf 16055351 18804069))) (.lf 26081950 30620845)) (.spT (.spC (.spT (.lf 13526878 15859375) (.lf 16031855 18802724)) (.spT (.lf 13526878 15828245) (.lf 16031855 18771594))) (.lf 26125938 30571077))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13500682 15799012) (.lf 16000808 18736661)) (.spT (.lf 13487562 15786317) (.lf 15985258 18721111))) (.lf 26100684 30524739)) (.spT (.spC (.spT (.lf 13474397 15761684) (.lf 15969655 18693613)) (.spT (.lf 13461289 15741234) (.lf 15954121 18670311))) (.lf 26075208 30477952))) (.spC (.spT (.spC (.spT (.lf 13454665 15715589) (.lf 15946270 18643224)) (.spT (.lf 13441577 15702925) (.lf 15930758 18627713))) (.lf 26037024 30418063)) (.spT (.spC (.spT (.lf 13428457 15686112) (.lf 15915208 18608045)) (.spT (.lf 13415381 15657964) (.lf 15899711 18577051))) (.lf 26011610 30371390)))) (.spC (.spC (.spT (.spC (.spT (.lf 13402322 15641226) (.lf 15884233 18557472)) (.spT (.lf 13333773 15565148) (.lf 15876493 18541990))) (.lf 25986288 30324848)) (.spT (.spC (.spT (.lf 13320764 15540722) (.lf 15861003 18514660)) (.spT (.lf 13307775 15520422) (.lf 15845537 18491460))) (.lf 25960935 30278288))) (.spC (.spT (.spC (.spT (.lf 13294779 15506638) (.lf 15830063 18474774)) (.spT (.lf 13281809 15478646) (.lf 15814619 18443887))) (.lf 25922931 30228904)) (.spT (.spC (.spT (.lf 13275323 15468272) (.lf 15806897 18432065)) (.spT (.lf 13268844 15446575) (.lf 15799182 18408921))) (.lf 25897628 30182436)))))) = true) ∧
    (evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43198896 43198896) (.lf 42697227 52203541)) (.spT (.lf 43108428 43108428) (.lf 42634743 52099402))) (.spC (.spT (.lf 43019890 43019890) (.lf 42593087 51974526)) (.spT (.lf 42933242 42933242) (.lf 42509979 51849863)))) (.spC (.spC (.spT (.lf 42848442 42848442) (.lf 42468221 51745652)) (.spT (.lf 42765450 42765450) (.lf 42406042 51621294))) (.spC (.spT (.lf 42684229 42684229) (.lf 42344045 51517966)) (.spT (.lf 42604741 42604741) (.lf 42302714 51414637))))) (.spC (.spC (.spC (.spT (.lf 42526951 42526951) (.lf 42240674 51331121)) (.spT (.lf 42450823 42450823) (.lf 42199463 51207489))) (.spC (.spT (.lf 42376324 42376324) (.lf 42137688 51104544)) (.spT (.lf 42303420 42303420) (.lf 42096558 51022284)))) (.spC (.spC (.spT (.lf 42232079 42232079) (.lf 42055106 50919017)) (.spT (.lf 42162271 42162271) (.lf 42014057 50816393))) (.spC (.spT (.lf 42093964 42093964) (.lf 41973128 50734574)) (.spT (.lf 42027129 42027129) (.lf 41932158 50652636)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41961738 41961738) (.lf 41873688 50554304)) (.spT (.lf 41897763 41897763) (.lf 41853252 50472560))) (.spC (.spT (.lf 41835176 41835176) (.lf 41812380 50390835)) (.spT (.lf 41773951 41773951) (.lf 41771567 50309210)))) (.spC (.spC (.spT (.lf 41714063 41714063) (.lf 41710428 50207278)) (.spT (.lf 41655486 41655486) (.lf 41690062 50125812))) (.spC (.spT (.lf 41598196 41598196) (.lf 41669725 50064793)) (.spT (.lf 41542170 41542170) (.lf 41629052 49983446))))) (.spC (.spC (.spC (.spT (.lf 41487383 41487383) (.lf 41588477 49902178)) (.spT (.lf 41433815 41433815) (.lf 41568180 49841287))) (.spC (.spT (.lf 41381442 41381442) (.lf 41527586 49760109)) (.spT (.lf 41330243 41330243) (.lf 41507319 49679040)))) (.spC (.spC (.spT (.lf 41280198 41280198) (.lf 41486992 49618119)) (.spT (.lf 41231286 41231286) (.lf 41466745 49557377))) (.spC (.spT (.lf 41183488 41183488) (.lf 41426280 49476496)) (.spT (.lf 41136784 41136784) (.lf 41406062 49415842))))))) = true) :=
  ⟨c4_B4_sub_72, c4_B4_sub_73⟩
