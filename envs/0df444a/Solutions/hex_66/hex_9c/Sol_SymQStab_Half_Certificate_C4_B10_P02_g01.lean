-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B10_P02_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:22:00.045394+00:00
-- url     : https://prove2.me/submissions/880eb46b-239c-4440-82da-92323b1136c7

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
import Definitions.hex_9e.hex_51.Def_YuHalf_Cert_Data_C4_B10_Base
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

private theorem c4_B10_sub_62_p0 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12020284 16957765) (.lf 14180611 20032078)) (.spT (.lf 12008545 16933071) (.lf 14166763 20004381))) (.lf 22862618 32242280)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_62_p1 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11990952 16914024) (.lf 14146007 19980835)) (.spT (.lf 11963323 16872500) (.lf 14146007 19939310))) (.lf 22851460 32185078)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_62_p2 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11957498 16855063) (.lf 14139120 19920380)) (.spT (.lf 11945810 16802828) (.lf 14125299 19892738))) (.lf 22818008 32112963)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_62_p3 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11934149 16790069) (.lf 14111512 19849401)) (.spT (.lf 11920369 16748700) (.lf 14111512 19835593))) (.lf 22795736 32188168)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_62_p4 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11902876 16729547) (.lf 14090803 19798150)) (.spT (.lf 11904965 16691204) (.lf 14077002 19770548))) (.lf 22784578 32130877)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_62_p5 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11893350 16664764) (.lf 14063269 19741104)) (.spT (.lf 11881690 16640205) (.lf 14049481 19713529))) (.lf 22762349 32061799)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_62_p6 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11854295 16612812) (.lf 14049535 19686148)) (.spT (.lf 11844745 16584403) (.lf 14021987 19651713))) (.lf 22740120 32001698)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_62_p7 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11831108 16554959) (.lf 14022054 19622284)) (.spT (.lf 11819498 16530448) (.lf 14008294 19594763))) (.lf 22717913 31932688)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_62_p8 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11808011 16485824) (.lf 13994680 19574494)) (.spT (.lf 11794345 16465123) (.lf 13994680 19540125))) (.lf 22695835 31872934)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_62_p9 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11774926 16450034) (.lf 13987847 19509875)) (.spT (.lf 11763359 16425559) (.lf 13974106 19482394))) (.lf 22684753 31816051)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_62_p10 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11752045 16377381) (.lf 13960666 19458543)) (.spT (.lf 11740602 16353193) (.lf 13947073 19431356))) (.lf 22673628 31759104)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_62_p11 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11740580 16332605) (.lf 13947046 19410762)) (.spT (.lf 11729148 16308442) (.lf 13933466 19383601))) (.lf 22794871 31699322)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_62_p12 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11696226 16282526) (.lf 13926669 19356186)) (.spT (.lf 11690529 16256889) (.lf 13919885 19329051))) (.lf 22772654 31639552)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_62_p13 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11700579 16231017) (.lf 13899528 19298687)) (.spT (.lf 11673432 16210677) (.lf 13899528 19278346))) (.lf 22761535 31582836)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_62_p14 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11662038 16185524) (.lf 13885961 19250199)) (.spT (.lf 11656346 16159911) (.lf 13879184 19223091))) (.lf 22750415 31535124)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_62_p15 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11644974 16135616) (.lf 13865643 19195807)) (.spT (.lf 11639288 16089731) (.lf 13858873 19175496))) (.lf 22728220 31475517)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_62 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12020284 16957765) (.lf 14180611 20032078)) (.spT (.lf 12008545 16933071) (.lf 14166763 20004381))) (.lf 22862618 32242280)) (.spT (.spC (.spT (.lf 11990952 16914024) (.lf 14146007 19980835)) (.spT (.lf 11963323 16872500) (.lf 14146007 19939310))) (.lf 22851460 32185078))) (.spC (.spT (.spC (.spT (.lf 11957498 16855063) (.lf 14139120 19920380)) (.spT (.lf 11945810 16802828) (.lf 14125299 19892738))) (.lf 22818008 32112963)) (.spT (.spC (.spT (.lf 11934149 16790069) (.lf 14111512 19849401)) (.spT (.lf 11920369 16748700) (.lf 14111512 19835593))) (.lf 22795736 32188168)))) (.spC (.spC (.spT (.spC (.spT (.lf 11902876 16729547) (.lf 14090803 19798150)) (.spT (.lf 11904965 16691204) (.lf 14077002 19770548))) (.lf 22784578 32130877)) (.spT (.spC (.spT (.lf 11893350 16664764) (.lf 14063269 19741104)) (.spT (.lf 11881690 16640205) (.lf 14049481 19713529))) (.lf 22762349 32061799))) (.spC (.spT (.spC (.spT (.lf 11854295 16612812) (.lf 14049535 19686148)) (.spT (.lf 11844745 16584403) (.lf 14021987 19651713))) (.lf 22740120 32001698)) (.spT (.spC (.spT (.lf 11831108 16554959) (.lf 14022054 19622284)) (.spT (.lf 11819498 16530448) (.lf 14008294 19594763))) (.lf 22717913 31932688))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11808011 16485824) (.lf 13994680 19574494)) (.spT (.lf 11794345 16465123) (.lf 13994680 19540125))) (.lf 22695835 31872934)) (.spT (.spC (.spT (.lf 11774926 16450034) (.lf 13987847 19509875)) (.spT (.lf 11763359 16425559) (.lf 13974106 19482394))) (.lf 22684753 31816051))) (.spC (.spT (.spC (.spT (.lf 11752045 16377381) (.lf 13960666 19458543)) (.spT (.lf 11740602 16353193) (.lf 13947073 19431356))) (.lf 22673628 31759104)) (.spT (.spC (.spT (.lf 11740580 16332605) (.lf 13947046 19410762)) (.spT (.lf 11729148 16308442) (.lf 13933466 19383601))) (.lf 22794871 31699322)))) (.spC (.spC (.spT (.spC (.spT (.lf 11696226 16282526) (.lf 13926669 19356186)) (.spT (.lf 11690529 16256889) (.lf 13919885 19329051))) (.lf 22772654 31639552)) (.spT (.spC (.spT (.lf 11700579 16231017) (.lf 13899528 19298687)) (.spT (.lf 11673432 16210677) (.lf 13899528 19278346))) (.lf 22761535 31582836))) (.spC (.spT (.spC (.spT (.lf 11662038 16185524) (.lf 13885961 19250199)) (.spT (.lf 11656346 16159911) (.lf 13879184 19223091))) (.lf 22750415 31535124)) (.spT (.spC (.spT (.lf 11644974 16135616) (.lf 13865643 19195807)) (.spT (.lf 11639288 16089731) (.lf 13858873 19175496))) (.lf 22728220 31475517)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) c4_B10_sub_62_p0 c4_B10_sub_62_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) c4_B10_sub_62_p2 c4_B10_sub_62_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) c4_B10_sub_62_p4 c4_B10_sub_62_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) c4_B10_sub_62_p6 c4_B10_sub_62_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) c4_B10_sub_62_p8 c4_B10_sub_62_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) c4_B10_sub_62_p10 c4_B10_sub_62_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) c4_B10_sub_62_p12 c4_B10_sub_62_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) c4_B10_sub_62_p14 c4_B10_sub_62_p15))))

private theorem c4_B10_sub_63_p0 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 36504408 55476077) (.lf 36504408 55476077)) (.spC (.lf 36397670 54906807) (.lf 36397670 54906807))) (.spC (.spC (.lf 36255769 54374780) (.lf 36255769 54374780)) (.spC (.lf 36185026 53879579) (.lf 36185026 53879579)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_63_p1 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 36114797 53422629) (.lf 36114797 53422629)) (.spC (.lf 36009198 52965034) (.lf 36009198 52965034))) (.spC (.spC (.lf 35974102 52578868) (.lf 35974102 52578868)) (.spC (.lf 35939005 52192804) (.lf 35939005 52192804)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_63_p2 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35904797 51847602) (.lf 35904797 51847602)) (.spC (.lf 35869768 51497311) (.lf 35869768 51497311))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_63_p3 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 35869768 51217078) (.spC (.lf 35869768 51129506) (.lf 35869768 51129506))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_63_p4 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35869768 50989389) (.lf 35869768 50954360)) (.spC (.spT (.lf 31541557 44733707) (.lf 35887282 50901834)) (.spT (.lf 31541557 44663615) (.lf 35887282 50831742)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_63_p5 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31541542 44593183) (.lf 35887265 50761307)) (.spT (.lf 31541542 44523091) (.lf 35887265 50691214))) (.spC (.spT (.lf 31556943 44467527) (.lf 35904788 50638662)) (.spT (.lf 31556943 44397400) (.lf 35904788 50568536)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_63_p6 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31556943 44397409) (.lf 35904788 50498418)) (.spT (.lf 31572351 44341835) (.lf 35922320 50445823))) (.spC (.spT (.lf 31572359 44219035) (.lf 35922328 50393185)) (.spT (.lf 31572359 44219035) (.lf 35922328 50323024)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_63_p7 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31517573 44093137) (.lf 35939860 50270301)) (.spT (.lf 31587768 44110686) (.lf 35939860 50217654))) (.spC (.spT (.lf 31587737 44058080) (.lf 35939826 50165042)) (.spT (.lf 31603176 43914602) (.lf 35957392 50094779)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_63_p8 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31618638 43876404) (.lf 35974983 50059604)) (.spT (.lf 31563778 43820687) (.lf 35992549 50006906))) (.spC (.spT (.lf 31634084 43767953) (.lf 35992558 49954174)) (.spT (.lf 31579198 43782541) (.lf 36010132 49901451)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_63 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 36504408 55476077) (.lf 36504408 55476077)) (.spC (.lf 36397670 54906807) (.lf 36397670 54906807))) (.spC (.spC (.lf 36255769 54374780) (.lf 36255769 54374780)) (.spC (.lf 36185026 53879579) (.lf 36185026 53879579)))) (.spC (.spC (.spC (.lf 36114797 53422629) (.lf 36114797 53422629)) (.spC (.lf 36009198 52965034) (.lf 36009198 52965034))) (.spC (.spC (.lf 35974102 52578868) (.lf 35974102 52578868)) (.spC (.lf 35939005 52192804) (.lf 35939005 52192804))))) (.spC (.spC (.spC (.spC (.lf 35904797 51847602) (.lf 35904797 51847602)) (.spC (.lf 35869768 51497311) (.lf 35869768 51497311))) (.spC (.spC (.lf 35869768 51217078) (.spC (.lf 35869768 51129506) (.lf 35869768 51129506))) (.spC (.spC (.lf 35869768 50989389) (.lf 35869768 50954360)) (.spC (.spT (.lf 31541557 44733707) (.lf 35887282 50901834)) (.spT (.lf 31541557 44663615) (.lf 35887282 50831742)))))) (.spC (.spC (.spC (.spC (.spT (.lf 31541542 44593183) (.lf 35887265 50761307)) (.spT (.lf 31541542 44523091) (.lf 35887265 50691214))) (.spC (.spT (.lf 31556943 44467527) (.lf 35904788 50638662)) (.spT (.lf 31556943 44397400) (.lf 35904788 50568536)))) (.spC (.spC (.spT (.lf 31556943 44397409) (.lf 35904788 50498418)) (.spT (.lf 31572351 44341835) (.lf 35922320 50445823))) (.spC (.spT (.lf 31572359 44219035) (.lf 35922328 50393185)) (.spT (.lf 31572359 44219035) (.lf 35922328 50323024))))) (.spC (.spC (.spC (.spT (.lf 31517573 44093137) (.lf 35939860 50270301)) (.spT (.lf 31587768 44110686) (.lf 35939860 50217654))) (.spC (.spT (.lf 31587737 44058080) (.lf 35939826 50165042)) (.spT (.lf 31603176 43914602) (.lf 35957392 50094779)))) (.spC (.spC (.spT (.lf 31618638 43876404) (.lf 35974983 50059604)) (.spT (.lf 31563778 43820687) (.lf 35992549 50006906))) (.spC (.spT (.lf 31634084 43767953) (.lf 35992558 49954174)) (.spT (.lf 31579198 43782541) (.lf 36010132 49901451)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B10_sub_63_p0 c4_B10_sub_63_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B10_sub_63_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B10_sub_63_p3 c4_B10_sub_63_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B10_sub_63_p5 c4_B10_sub_63_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B10_sub_63_p7 c4_B10_sub_63_p8))))

private theorem c4_B10_sub_64_p0 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53188411 80838321) (.lf 61334384 93536455)) (.spT (.lf 52922983 80455379) (.lf 61304450 93147316))) (.spC (.spT (.lf 52897028 80101783) (.lf 61274385 92787496)) (.spT (.lf 52871224 79749292) (.lf 61244495 92428817)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_64_p1 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52845622 79427341) (.lf 61214839 92100726)) (.spT (.lf 52845622 79337671) (.lf 61214839 91771935))) (.spC (.spT (.lf 52845622 79038771) (.lf 61214839 91473035)) (.spT (.lf 52819819 78745941) (.lf 61184948 91174134)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_64_p2 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52819819 78447041) (.lf 61184948 90875233)) (.spT (.lf 52845622 78171959) (.lf 61214839 90606223))) (.spC (.spT (.lf 52845622 77932838) (.lf 61214839 90367102)) (.spT (.lf 52871426 77657756) (.lf 61244729 90098092)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_64_p3 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52777452 77413172) (.lf 61274502 89859555)) (.spT (.lf 52803222 77167741) (.lf 61304421 89620202))) (.spC (.spT (.lf 52829043 76951896) (.lf 61334399 89410446)) (.spT (.lf 52880634 76820052) (.lf 61394296 89170858)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_64_p4 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52904569 76635799) (.lf 61422085 88992195)) (.spT (.lf 52930402 76419827) (.lf 61452076 88782257))) (.spC (.spT (.lf 52982104 76227789) (.lf 61512103 88602294)) (.spT (.lf 53033844 76035494) (.lf 61572173 88422083)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_64_p5 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53085889 75962621) (.lf 61632597 88240989)) (.spT (.lf 53137730 75770066) (.lf 61692785 88060425))) (.spC (.spT (.lf 53189674 75607464) (.lf 61753090 87909837)) (.spT (.lf 53120887 75444685) (.lf 61813396 87759073)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_64_p6 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53172714 75280870) (.lf 61873704 87607272)) (.spT (.lf 53250680 75141831) (.lf 61964428 87486307))) (.spC (.spT (.lf 53302708 74978386) (.lf 62024970 87334923)) (.spT (.lf 53380826 74839075) (.lf 62115871 87213721)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_64_p7 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53458869 74699856) (.lf 62206684 87092593)) (.spT (.lf 53537254 74590472) (.lf 62297896 87001381))) (.spC (.spT (.lf 53589511 74578447) (.lf 62358704 86879676)) (.spT (.lf 53694281 74462963) (.lf 62480617 86788241)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_64 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 53188411 80838321) (.lf 61334384 93536455)) (.spT (.lf 52922983 80455379) (.lf 61304450 93147316))) (.spC (.spT (.lf 52897028 80101783) (.lf 61274385 92787496)) (.spT (.lf 52871224 79749292) (.lf 61244495 92428817)))) (.spC (.spC (.spT (.lf 52845622 79427341) (.lf 61214839 92100726)) (.spT (.lf 52845622 79337671) (.lf 61214839 91771935))) (.spC (.spT (.lf 52845622 79038771) (.lf 61214839 91473035)) (.spT (.lf 52819819 78745941) (.lf 61184948 91174134))))) (.spC (.spC (.spC (.spT (.lf 52819819 78447041) (.lf 61184948 90875233)) (.spT (.lf 52845622 78171959) (.lf 61214839 90606223))) (.spC (.spT (.lf 52845622 77932838) (.lf 61214839 90367102)) (.spT (.lf 52871426 77657756) (.lf 61244729 90098092)))) (.spC (.spC (.spT (.lf 52777452 77413172) (.lf 61274502 89859555)) (.spT (.lf 52803222 77167741) (.lf 61304421 89620202))) (.spC (.spT (.lf 52829043 76951896) (.lf 61334399 89410446)) (.spT (.lf 52880634 76820052) (.lf 61394296 89170858)))))) (.spC (.spC (.spC (.spC (.spT (.lf 52904569 76635799) (.lf 61422085 88992195)) (.spT (.lf 52930402 76419827) (.lf 61452076 88782257))) (.spC (.spT (.lf 52982104 76227789) (.lf 61512103 88602294)) (.spT (.lf 53033844 76035494) (.lf 61572173 88422083)))) (.spC (.spC (.spT (.lf 53085889 75962621) (.lf 61632597 88240989)) (.spT (.lf 53137730 75770066) (.lf 61692785 88060425))) (.spC (.spT (.lf 53189674 75607464) (.lf 61753090 87909837)) (.spT (.lf 53120887 75444685) (.lf 61813396 87759073))))) (.spC (.spC (.spC (.spT (.lf 53172714 75280870) (.lf 61873704 87607272)) (.spT (.lf 53250680 75141831) (.lf 61964428 87486307))) (.spC (.spT (.lf 53302708 74978386) (.lf 62024970 87334923)) (.spT (.lf 53380826 74839075) (.lf 62115871 87213721)))) (.spC (.spC (.spT (.lf 53458869 74699856) (.lf 62206684 87092593)) (.spT (.lf 53537254 74590472) (.lf 62297896 87001381))) (.spC (.spT (.lf 53589511 74578447) (.lf 62358704 86879676)) (.spT (.lf 53694281 74462963) (.lf 62480617 86788241))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B10_sub_64_p0 c4_B10_sub_64_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B10_sub_64_p2 c4_B10_sub_64_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B10_sub_64_p4 c4_B10_sub_64_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B10_sub_64_p6 c4_B10_sub_64_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12020284 16957765) (.lf 14180611 20032078)) (.spT (.lf 12008545 16933071) (.lf 14166763 20004381))) (.lf 22862618 32242280)) (.spT (.spC (.spT (.lf 11990952 16914024) (.lf 14146007 19980835)) (.spT (.lf 11963323 16872500) (.lf 14146007 19939310))) (.lf 22851460 32185078))) (.spC (.spT (.spC (.spT (.lf 11957498 16855063) (.lf 14139120 19920380)) (.spT (.lf 11945810 16802828) (.lf 14125299 19892738))) (.lf 22818008 32112963)) (.spT (.spC (.spT (.lf 11934149 16790069) (.lf 14111512 19849401)) (.spT (.lf 11920369 16748700) (.lf 14111512 19835593))) (.lf 22795736 32188168)))) (.spC (.spC (.spT (.spC (.spT (.lf 11902876 16729547) (.lf 14090803 19798150)) (.spT (.lf 11904965 16691204) (.lf 14077002 19770548))) (.lf 22784578 32130877)) (.spT (.spC (.spT (.lf 11893350 16664764) (.lf 14063269 19741104)) (.spT (.lf 11881690 16640205) (.lf 14049481 19713529))) (.lf 22762349 32061799))) (.spC (.spT (.spC (.spT (.lf 11854295 16612812) (.lf 14049535 19686148)) (.spT (.lf 11844745 16584403) (.lf 14021987 19651713))) (.lf 22740120 32001698)) (.spT (.spC (.spT (.lf 11831108 16554959) (.lf 14022054 19622284)) (.spT (.lf 11819498 16530448) (.lf 14008294 19594763))) (.lf 22717913 31932688))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11808011 16485824) (.lf 13994680 19574494)) (.spT (.lf 11794345 16465123) (.lf 13994680 19540125))) (.lf 22695835 31872934)) (.spT (.spC (.spT (.lf 11774926 16450034) (.lf 13987847 19509875)) (.spT (.lf 11763359 16425559) (.lf 13974106 19482394))) (.lf 22684753 31816051))) (.spC (.spT (.spC (.spT (.lf 11752045 16377381) (.lf 13960666 19458543)) (.spT (.lf 11740602 16353193) (.lf 13947073 19431356))) (.lf 22673628 31759104)) (.spT (.spC (.spT (.lf 11740580 16332605) (.lf 13947046 19410762)) (.spT (.lf 11729148 16308442) (.lf 13933466 19383601))) (.lf 22794871 31699322)))) (.spC (.spC (.spT (.spC (.spT (.lf 11696226 16282526) (.lf 13926669 19356186)) (.spT (.lf 11690529 16256889) (.lf 13919885 19329051))) (.lf 22772654 31639552)) (.spT (.spC (.spT (.lf 11700579 16231017) (.lf 13899528 19298687)) (.spT (.lf 11673432 16210677) (.lf 13899528 19278346))) (.lf 22761535 31582836))) (.spC (.spT (.spC (.spT (.lf 11662038 16185524) (.lf 13885961 19250199)) (.spT (.lf 11656346 16159911) (.lf 13879184 19223091))) (.lf 22750415 31535124)) (.spT (.spC (.spT (.lf 11644974 16135616) (.lf 13865643 19195807)) (.spT (.lf 11639288 16089731) (.lf 13858873 19175496))) (.lf 22728220 31475517)))))) = true) ∧
    (evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 36504408 55476077) (.lf 36504408 55476077)) (.spC (.lf 36397670 54906807) (.lf 36397670 54906807))) (.spC (.spC (.lf 36255769 54374780) (.lf 36255769 54374780)) (.spC (.lf 36185026 53879579) (.lf 36185026 53879579)))) (.spC (.spC (.spC (.lf 36114797 53422629) (.lf 36114797 53422629)) (.spC (.lf 36009198 52965034) (.lf 36009198 52965034))) (.spC (.spC (.lf 35974102 52578868) (.lf 35974102 52578868)) (.spC (.lf 35939005 52192804) (.lf 35939005 52192804))))) (.spC (.spC (.spC (.spC (.lf 35904797 51847602) (.lf 35904797 51847602)) (.spC (.lf 35869768 51497311) (.lf 35869768 51497311))) (.spC (.spC (.lf 35869768 51217078) (.spC (.lf 35869768 51129506) (.lf 35869768 51129506))) (.spC (.spC (.lf 35869768 50989389) (.lf 35869768 50954360)) (.spC (.spT (.lf 31541557 44733707) (.lf 35887282 50901834)) (.spT (.lf 31541557 44663615) (.lf 35887282 50831742)))))) (.spC (.spC (.spC (.spC (.spT (.lf 31541542 44593183) (.lf 35887265 50761307)) (.spT (.lf 31541542 44523091) (.lf 35887265 50691214))) (.spC (.spT (.lf 31556943 44467527) (.lf 35904788 50638662)) (.spT (.lf 31556943 44397400) (.lf 35904788 50568536)))) (.spC (.spC (.spT (.lf 31556943 44397409) (.lf 35904788 50498418)) (.spT (.lf 31572351 44341835) (.lf 35922320 50445823))) (.spC (.spT (.lf 31572359 44219035) (.lf 35922328 50393185)) (.spT (.lf 31572359 44219035) (.lf 35922328 50323024))))) (.spC (.spC (.spC (.spT (.lf 31517573 44093137) (.lf 35939860 50270301)) (.spT (.lf 31587768 44110686) (.lf 35939860 50217654))) (.spC (.spT (.lf 31587737 44058080) (.lf 35939826 50165042)) (.spT (.lf 31603176 43914602) (.lf 35957392 50094779)))) (.spC (.spC (.spT (.lf 31618638 43876404) (.lf 35974983 50059604)) (.spT (.lf 31563778 43820687) (.lf 35992549 50006906))) (.spC (.spT (.lf 31634084 43767953) (.lf 35992558 49954174)) (.spT (.lf 31579198 43782541) (.lf 36010132 49901451)))))))) = true) ∧
    (evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 53188411 80838321) (.lf 61334384 93536455)) (.spT (.lf 52922983 80455379) (.lf 61304450 93147316))) (.spC (.spT (.lf 52897028 80101783) (.lf 61274385 92787496)) (.spT (.lf 52871224 79749292) (.lf 61244495 92428817)))) (.spC (.spC (.spT (.lf 52845622 79427341) (.lf 61214839 92100726)) (.spT (.lf 52845622 79337671) (.lf 61214839 91771935))) (.spC (.spT (.lf 52845622 79038771) (.lf 61214839 91473035)) (.spT (.lf 52819819 78745941) (.lf 61184948 91174134))))) (.spC (.spC (.spC (.spT (.lf 52819819 78447041) (.lf 61184948 90875233)) (.spT (.lf 52845622 78171959) (.lf 61214839 90606223))) (.spC (.spT (.lf 52845622 77932838) (.lf 61214839 90367102)) (.spT (.lf 52871426 77657756) (.lf 61244729 90098092)))) (.spC (.spC (.spT (.lf 52777452 77413172) (.lf 61274502 89859555)) (.spT (.lf 52803222 77167741) (.lf 61304421 89620202))) (.spC (.spT (.lf 52829043 76951896) (.lf 61334399 89410446)) (.spT (.lf 52880634 76820052) (.lf 61394296 89170858)))))) (.spC (.spC (.spC (.spC (.spT (.lf 52904569 76635799) (.lf 61422085 88992195)) (.spT (.lf 52930402 76419827) (.lf 61452076 88782257))) (.spC (.spT (.lf 52982104 76227789) (.lf 61512103 88602294)) (.spT (.lf 53033844 76035494) (.lf 61572173 88422083)))) (.spC (.spC (.spT (.lf 53085889 75962621) (.lf 61632597 88240989)) (.spT (.lf 53137730 75770066) (.lf 61692785 88060425))) (.spC (.spT (.lf 53189674 75607464) (.lf 61753090 87909837)) (.spT (.lf 53120887 75444685) (.lf 61813396 87759073))))) (.spC (.spC (.spC (.spT (.lf 53172714 75280870) (.lf 61873704 87607272)) (.spT (.lf 53250680 75141831) (.lf 61964428 87486307))) (.spC (.spT (.lf 53302708 74978386) (.lf 62024970 87334923)) (.spT (.lf 53380826 74839075) (.lf 62115871 87213721)))) (.spC (.spC (.spT (.lf 53458869 74699856) (.lf 62206684 87092593)) (.spT (.lf 53537254 74590472) (.lf 62297896 87001381))) (.spC (.spT (.lf 53589511 74578447) (.lf 62358704 86879676)) (.spT (.lf 53694281 74462963) (.lf 62480617 86788241))))))) = true) :=
  ⟨c4_B10_sub_62, c4_B10_sub_63, c4_B10_sub_64⟩
