-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P06_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:32:56.720243+00:00
-- url     : https://prove2.me/submissions/c148e0d3-8e8e-4fa6-9077-20edea81dbcf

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_99_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10003046 10003046) (.lf 12499281 12499281)) (.spT (.lf 9989958 9989958) (.lf 12485899 12485899))) (.spC (.spT (.lf 14995515 14995515) (.lf 15995075 16471284)) (.spT (.lf 14981839 14981839) (.lf 15987265 16455664)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_99_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9976924 9976924) (.lf 12472575 12472575)) (.spT (.lf 9963944 9963944) (.lf 12459310 12459310))) (.spC (.spT (.lf 14968227 14968227) (.lf 15971630 16447684)) (.spT (.lf 14954677 14954677) (.lf 15956040 16432094)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_99_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21228886 21228886) (.lf 26221060 26221060)) (.spT (.lf 21200215 21200215) (.lf 26191232 26191232))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_99_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9951017 9951017) (.lf 12446104 12446104)) (.spT (.lf 9938143 9938143) (.lf 12432955 12432955))) (.spC (.spT (.lf 14941191 14941191) (.lf 15948268 16419764)) (.spT (.lf 14927766 14927766) (.lf 15932709 16404204)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_99_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9925322 9925322) (.lf 12419863 12419863)) (.spT (.lf 9912553 9912553) (.lf 12406828 12406828))) (.spC (.spT (.lf 14914404 14914404) (.lf 15917104 16389658)) (.spT (.lf 14901104 14901104) (.lf 15909335 16374122)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_99_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21171843 21171843) (.lf 26161740 26161740)) (.spT (.lf 21143765 21143765) (.lf 26132580 26132580))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_99_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9899837 9899837) (.lf 12393851 12393851)) (.spT (.lf 9887172 9887172) (.lf 12380929 12380929))) (.spC (.spT (.lf 14887864 14887864) (.lf 15896802 16364325)) (.spT (.lf 14874686 14874686) (.lf 15881278 16348801)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_99_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9874559 9874559) (.lf 12368064 12368064)) (.spT (.lf 9861998 9861998) (.lf 12355254 12355254))) (.spC (.spT (.lf 14861568 14861568) (.lf 15865693 16333062)) (.spT (.lf 14848511 14848511) (.lf 15857946 16317568)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_99_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21115979 21115979) (.lf 26103749 26103749)) (.spT (.lf 21088482 21088482) (.lf 26075242 26075242))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_99_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9849487 9849487) (.lf 12342500 12342500)) (.spT (.lf 9837027 9837027) (.lf 12329801 12329801))) (.spC (.spT (.lf 14835513 14835513) (.lf 15842532 16308968)) (.spT (.lf 14822575 14822575) (.lf 15827061 16293497)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_99_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9824617 9824617) (.lf 12317156 12317156)) (.spT (.lf 9812257 9812257) (.lf 12304566 12304566))) (.spC (.spT (.lf 14809696 14809696) (.lf 15814322 16275288)) (.spT (.lf 14796876 14796876) (.lf 15806597 16267562)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_99_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21061269 21061269) (.lf 26047055 26047055)) (.spT (.lf 21034338 21034338) (.lf 26019185 26019185))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_99 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10003046 10003046) (.lf 12499281 12499281)) (.spT (.lf 9989958 9989958) (.lf 12485899 12485899))) (.spC (.spT (.lf 14995515 14995515) (.lf 15995075 16471284)) (.spT (.lf 14981839 14981839) (.lf 15987265 16455664)))) (.spT (.spC (.spT (.lf 9976924 9976924) (.lf 12472575 12472575)) (.spT (.lf 9963944 9963944) (.lf 12459310 12459310))) (.spC (.spT (.lf 14968227 14968227) (.lf 15971630 16447684)) (.spT (.lf 14954677 14954677) (.lf 15956040 16432094))))) (.spC (.spT (.lf 21228886 21228886) (.lf 26221060 26221060)) (.spT (.lf 21200215 21200215) (.lf 26191232 26191232)))) (.spT (.spC (.spT (.spC (.spT (.lf 9951017 9951017) (.lf 12446104 12446104)) (.spT (.lf 9938143 9938143) (.lf 12432955 12432955))) (.spC (.spT (.lf 14941191 14941191) (.lf 15948268 16419764)) (.spT (.lf 14927766 14927766) (.lf 15932709 16404204)))) (.spT (.spC (.spT (.lf 9925322 9925322) (.lf 12419863 12419863)) (.spT (.lf 9912553 9912553) (.lf 12406828 12406828))) (.spC (.spT (.lf 14914404 14914404) (.lf 15917104 16389658)) (.spT (.lf 14901104 14901104) (.lf 15909335 16374122))))) (.spC (.spT (.lf 21171843 21171843) (.lf 26161740 26161740)) (.spT (.lf 21143765 21143765) (.lf 26132580 26132580))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9899837 9899837) (.lf 12393851 12393851)) (.spT (.lf 9887172 9887172) (.lf 12380929 12380929))) (.spC (.spT (.lf 14887864 14887864) (.lf 15896802 16364325)) (.spT (.lf 14874686 14874686) (.lf 15881278 16348801)))) (.spT (.spC (.spT (.lf 9874559 9874559) (.lf 12368064 12368064)) (.spT (.lf 9861998 9861998) (.lf 12355254 12355254))) (.spC (.spT (.lf 14861568 14861568) (.lf 15865693 16333062)) (.spT (.lf 14848511 14848511) (.lf 15857946 16317568))))) (.spC (.spT (.lf 21115979 21115979) (.lf 26103749 26103749)) (.spT (.lf 21088482 21088482) (.lf 26075242 26075242)))) (.spT (.spC (.spT (.spC (.spT (.lf 9849487 9849487) (.lf 12342500 12342500)) (.spT (.lf 9837027 9837027) (.lf 12329801 12329801))) (.spC (.spT (.lf 14835513 14835513) (.lf 15842532 16308968)) (.spT (.lf 14822575 14822575) (.lf 15827061 16293497)))) (.spT (.spC (.spT (.lf 9824617 9824617) (.lf 12317156 12317156)) (.spT (.lf 9812257 9812257) (.lf 12304566 12304566))) (.spC (.spT (.lf 14809696 14809696) (.lf 15814322 16275288)) (.spT (.lf 14796876 14796876) (.lf 15806597 16267562))))) (.spC (.spT (.lf 21061269 21061269) (.lf 26047055 26047055)) (.spT (.lf 21034338 21034338) (.lf 26019185 26019185)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩) (by decide +kernel) c4_B0c_sub_99_p0 c4_B0c_sub_99_p1) c4_B0c_sub_99_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩) (by decide +kernel) c4_B0c_sub_99_p3 c4_B0c_sub_99_p4) c4_B0c_sub_99_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩) (by decide +kernel) c4_B0c_sub_99_p6 c4_B0c_sub_99_p7) c4_B0c_sub_99_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩) (by decide +kernel) c4_B0c_sub_99_p9 c4_B0c_sub_99_p10) c4_B0c_sub_99_p11)))

private theorem c4_B0c_sub_100_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9799947 9799947) (.lf 12292031 12292031)) (.spT (.lf 9787687 9787687) (.lf 12279549 12279549))) (.spC (.spT (.lf 14784114 14784114) (.lf 15796090 16255046)) (.spT (.lf 14771410 14771410) (.lf 15780679 16239635)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_100_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9775476 9775476) (.lf 12267120 12267120)) (.spT (.lf 9763313 9763313) (.lf 12254745 12254745))) (.spC (.spT (.lf 14758765 14758765) (.lf 15765117 16223920)) (.spT (.lf 14746177 14746177) (.lf 15757427 16216229)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_100_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21007685 21007685) (.lf 25991629 25991629)) (.spT (.lf 20981307 20981307) (.lf 25964383 25964383))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_100_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9751200 9751200) (.lf 12242423 12242423)) (.spT (.lf 9739134 9739134) (.lf 12230153 12230153))) (.spC (.spT (.lf 14733645 14733645) (.lf 15742790 16199693)) (.spT (.lf 14721171 14721171) (.lf 15727432 16184335)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_100_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9727117 9727117) (.lf 12217935 12217935)) (.spT (.lf 9715148 9715148) (.lf 12205770 12205770))) (.spC (.spT (.lf 14708754 14708754) (.lf 15722795 16174177)) (.spT (.lf 14696392 14696392) (.lf 15707441 16166500)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_100_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20955202 20955202) (.lf 25937442 25937442)) (.spT (.lf 20929365 20929365) (.lf 25910804 25910804))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_100_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9703226 9703226) (.lf 12193656 12193656)) (.spT (.lf 9691351 9691351) (.lf 12181594 12181594))) (.spC (.spT (.lf 14684086 14684086) (.lf 15696811 16143357)) (.spT (.lf 14671836 14671836) (.lf 15681497 16135700)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_100_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9679524 9679524) (.lf 12169583 12169583)) (.spT (.lf 9667743 9667743) (.lf 12157622 12157622))) (.spC (.spT (.lf 14659641 14659641) (.lf 15669272 16120807)) (.spT (.lf 14647501 14647501) (.lf 15661625 16113160)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_100_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20903794 20903794) (.lf 25884466 25884466)) (.spT (.lf 20878486 20878486) (.lf 25858423 25858423))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_100_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9656009 9656009) (.lf 12145712 12145712)) (.spT (.lf 9644320 9644320) (.lf 12133853 12133853))) (.spC (.spT (.lf 14635416 14635416) (.lf 15646274 16093229)) (.spT (.lf 14623385 14623385) (.lf 15638638 16085593)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_100_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9632678 9632678) (.lf 12122043 12122043)) (.spT (.lf 9621082 9621082) (.lf 12110283 12110283))) (.spC (.spT (.lf 14611408 14611408) (.lf 15623455 16070275)) (.spT (.lf 14599485 14599485) (.lf 15615834 16062653)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_100_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20853438 20853438) (.lf 25832673 25832673)) (.spT (.lf 20828646 20828646) (.lf 25807212 25807212))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_100 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9799947 9799947) (.lf 12292031 12292031)) (.spT (.lf 9787687 9787687) (.lf 12279549 12279549))) (.spC (.spT (.lf 14784114 14784114) (.lf 15796090 16255046)) (.spT (.lf 14771410 14771410) (.lf 15780679 16239635)))) (.spT (.spC (.spT (.lf 9775476 9775476) (.lf 12267120 12267120)) (.spT (.lf 9763313 9763313) (.lf 12254745 12254745))) (.spC (.spT (.lf 14758765 14758765) (.lf 15765117 16223920)) (.spT (.lf 14746177 14746177) (.lf 15757427 16216229))))) (.spC (.spT (.lf 21007685 21007685) (.lf 25991629 25991629)) (.spT (.lf 20981307 20981307) (.lf 25964383 25964383)))) (.spT (.spC (.spT (.spC (.spT (.lf 9751200 9751200) (.lf 12242423 12242423)) (.spT (.lf 9739134 9739134) (.lf 12230153 12230153))) (.spC (.spT (.lf 14733645 14733645) (.lf 15742790 16199693)) (.spT (.lf 14721171 14721171) (.lf 15727432 16184335)))) (.spT (.spC (.spT (.lf 9727117 9727117) (.lf 12217935 12217935)) (.spT (.lf 9715148 9715148) (.lf 12205770 12205770))) (.spC (.spT (.lf 14708754 14708754) (.lf 15722795 16174177)) (.spT (.lf 14696392 14696392) (.lf 15707441 16166500))))) (.spC (.spT (.lf 20955202 20955202) (.lf 25937442 25937442)) (.spT (.lf 20929365 20929365) (.lf 25910804 25910804))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9703226 9703226) (.lf 12193656 12193656)) (.spT (.lf 9691351 9691351) (.lf 12181594 12181594))) (.spC (.spT (.lf 14684086 14684086) (.lf 15696811 16143357)) (.spT (.lf 14671836 14671836) (.lf 15681497 16135700)))) (.spT (.spC (.spT (.lf 9679524 9679524) (.lf 12169583 12169583)) (.spT (.lf 9667743 9667743) (.lf 12157622 12157622))) (.spC (.spT (.lf 14659641 14659641) (.lf 15669272 16120807)) (.spT (.lf 14647501 14647501) (.lf 15661625 16113160))))) (.spC (.spT (.lf 20903794 20903794) (.lf 25884466 25884466)) (.spT (.lf 20878486 20878486) (.lf 25858423 25858423)))) (.spT (.spC (.spT (.spC (.spT (.lf 9656009 9656009) (.lf 12145712 12145712)) (.spT (.lf 9644320 9644320) (.lf 12133853 12133853))) (.spC (.spT (.lf 14635416 14635416) (.lf 15646274 16093229)) (.spT (.lf 14623385 14623385) (.lf 15638638 16085593)))) (.spT (.spC (.spT (.lf 9632678 9632678) (.lf 12122043 12122043)) (.spT (.lf 9621082 9621082) (.lf 12110283 12110283))) (.spC (.spT (.lf 14611408 14611408) (.lf 15623455 16070275)) (.spT (.lf 14599485 14599485) (.lf 15615834 16062653))))) (.spC (.spT (.lf 20853438 20853438) (.lf 25832673 25832673)) (.spT (.lf 20828646 20828646) (.lf 25807212 25807212)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩) (by decide +kernel) c4_B0c_sub_100_p0 c4_B0c_sub_100_p1) c4_B0c_sub_100_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩) (by decide +kernel) c4_B0c_sub_100_p3 c4_B0c_sub_100_p4) c4_B0c_sub_100_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩) (by decide +kernel) c4_B0c_sub_100_p6 c4_B0c_sub_100_p7) c4_B0c_sub_100_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩) (by decide +kernel) c4_B0c_sub_100_p9 c4_B0c_sub_100_p10) c4_B0c_sub_100_p11)))

private theorem c4_B0c_sub_101_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41811606 41811606) (.lf 52929649 52929649)) (.spT (.lf 41665844 41665844) (.lf 52759641 52759641))) (.spT (.spC (.lf 40896679 42037519) (.lf 40896679 42037519)) (.lf 52509996 52509996))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_101_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 40573379 41737851) (.lf 40573379 41737851)) (.lf 52186819 52186819)) (.spT (.spC (.lf 40291669 41412259) (.lf 40291669 41412259)) (.lf 51874268 51874268))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_101_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 40037038 41159300) (.lf 40037038 41159300)) (.lf 51571887 51571887)) (.spT (.spC (.lf 39803131 40926431) (.lf 39803131 40926431)) (.lf 51279246 51279246))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_101_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 39570643 40695102) (.lf 39570643 40695102)) (.lf 50995939 50995939)) (.spT (.spC (.lf 39320317 40467748) (.lf 39320317 40467748)) (.lf 50721583 50721583))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_101_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 39085155 40234061) (.lf 39085155 40234061)) (.lf 50455815 50455815)) (.spT (.spC (.lf 38899936 40006602) (.lf 38899936 40006602)) (.lf 50198293 50198293))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_101_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 38667741 39775246) (.lf 38667741 39775246)) (.lf 49948690 49948690)) (.spT (.spC (.lf 38441834 39550342) (.lf 38441834 39550342)) (.lf 49706700 49706700))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_101_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 38273300 39382557) (.lf 38273300 39382557)) (.lf 49472031 49472031)) (.spT (.spC (.lf 38068231 39178399) (.lf 38068231 39178399)) (.lf 49244404 49244404))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_101_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 37901354 39012262) (.lf 37901354 39012262)) (.lf 49023559 49023559)) (.spT (.spC (.lf 37716739 38828467) (.lf 37716739 38828467)) (.lf 48809243 48809243))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_101 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41811606 41811606) (.lf 52929649 52929649)) (.spT (.lf 41665844 41665844) (.lf 52759641 52759641))) (.spT (.spC (.lf 40896679 42037519) (.lf 40896679 42037519)) (.lf 52509996 52509996))) (.spC (.spT (.spC (.lf 40573379 41737851) (.lf 40573379 41737851)) (.lf 52186819 52186819)) (.spT (.spC (.lf 40291669 41412259) (.lf 40291669 41412259)) (.lf 51874268 51874268)))) (.spC (.spC (.spT (.spC (.lf 40037038 41159300) (.lf 40037038 41159300)) (.lf 51571887 51571887)) (.spT (.spC (.lf 39803131 40926431) (.lf 39803131 40926431)) (.lf 51279246 51279246))) (.spC (.spT (.spC (.lf 39570643 40695102) (.lf 39570643 40695102)) (.lf 50995939 50995939)) (.spT (.spC (.lf 39320317 40467748) (.lf 39320317 40467748)) (.lf 50721583 50721583))))) (.spC (.spC (.spC (.spT (.spC (.lf 39085155 40234061) (.lf 39085155 40234061)) (.lf 50455815 50455815)) (.spT (.spC (.lf 38899936 40006602) (.lf 38899936 40006602)) (.lf 50198293 50198293))) (.spC (.spT (.spC (.lf 38667741 39775246) (.lf 38667741 39775246)) (.lf 49948690 49948690)) (.spT (.spC (.lf 38441834 39550342) (.lf 38441834 39550342)) (.lf 49706700 49706700)))) (.spC (.spC (.spT (.spC (.lf 38273300 39382557) (.lf 38273300 39382557)) (.lf 49472031 49472031)) (.spT (.spC (.lf 38068231 39178399) (.lf 38068231 39178399)) (.lf 49244404 49244404))) (.spC (.spT (.spC (.lf 37901354 39012262) (.lf 37901354 39012262)) (.lf 49023559 49023559)) (.spT (.spC (.lf 37716739 38828467) (.lf 37716739 38828467)) (.lf 48809243 48809243)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) c4_B0c_sub_101_p0 c4_B0c_sub_101_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) c4_B0c_sub_101_p2 c4_B0c_sub_101_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) c4_B0c_sub_101_p4 c4_B0c_sub_101_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) c4_B0c_sub_101_p6 c4_B0c_sub_101_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10003046 10003046) (.lf 12499281 12499281)) (.spT (.lf 9989958 9989958) (.lf 12485899 12485899))) (.spC (.spT (.lf 14995515 14995515) (.lf 15995075 16471284)) (.spT (.lf 14981839 14981839) (.lf 15987265 16455664)))) (.spT (.spC (.spT (.lf 9976924 9976924) (.lf 12472575 12472575)) (.spT (.lf 9963944 9963944) (.lf 12459310 12459310))) (.spC (.spT (.lf 14968227 14968227) (.lf 15971630 16447684)) (.spT (.lf 14954677 14954677) (.lf 15956040 16432094))))) (.spC (.spT (.lf 21228886 21228886) (.lf 26221060 26221060)) (.spT (.lf 21200215 21200215) (.lf 26191232 26191232)))) (.spT (.spC (.spT (.spC (.spT (.lf 9951017 9951017) (.lf 12446104 12446104)) (.spT (.lf 9938143 9938143) (.lf 12432955 12432955))) (.spC (.spT (.lf 14941191 14941191) (.lf 15948268 16419764)) (.spT (.lf 14927766 14927766) (.lf 15932709 16404204)))) (.spT (.spC (.spT (.lf 9925322 9925322) (.lf 12419863 12419863)) (.spT (.lf 9912553 9912553) (.lf 12406828 12406828))) (.spC (.spT (.lf 14914404 14914404) (.lf 15917104 16389658)) (.spT (.lf 14901104 14901104) (.lf 15909335 16374122))))) (.spC (.spT (.lf 21171843 21171843) (.lf 26161740 26161740)) (.spT (.lf 21143765 21143765) (.lf 26132580 26132580))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9899837 9899837) (.lf 12393851 12393851)) (.spT (.lf 9887172 9887172) (.lf 12380929 12380929))) (.spC (.spT (.lf 14887864 14887864) (.lf 15896802 16364325)) (.spT (.lf 14874686 14874686) (.lf 15881278 16348801)))) (.spT (.spC (.spT (.lf 9874559 9874559) (.lf 12368064 12368064)) (.spT (.lf 9861998 9861998) (.lf 12355254 12355254))) (.spC (.spT (.lf 14861568 14861568) (.lf 15865693 16333062)) (.spT (.lf 14848511 14848511) (.lf 15857946 16317568))))) (.spC (.spT (.lf 21115979 21115979) (.lf 26103749 26103749)) (.spT (.lf 21088482 21088482) (.lf 26075242 26075242)))) (.spT (.spC (.spT (.spC (.spT (.lf 9849487 9849487) (.lf 12342500 12342500)) (.spT (.lf 9837027 9837027) (.lf 12329801 12329801))) (.spC (.spT (.lf 14835513 14835513) (.lf 15842532 16308968)) (.spT (.lf 14822575 14822575) (.lf 15827061 16293497)))) (.spT (.spC (.spT (.lf 9824617 9824617) (.lf 12317156 12317156)) (.spT (.lf 9812257 9812257) (.lf 12304566 12304566))) (.spC (.spT (.lf 14809696 14809696) (.lf 15814322 16275288)) (.spT (.lf 14796876 14796876) (.lf 15806597 16267562))))) (.spC (.spT (.lf 21061269 21061269) (.lf 26047055 26047055)) (.spT (.lf 21034338 21034338) (.lf 26019185 26019185)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9799947 9799947) (.lf 12292031 12292031)) (.spT (.lf 9787687 9787687) (.lf 12279549 12279549))) (.spC (.spT (.lf 14784114 14784114) (.lf 15796090 16255046)) (.spT (.lf 14771410 14771410) (.lf 15780679 16239635)))) (.spT (.spC (.spT (.lf 9775476 9775476) (.lf 12267120 12267120)) (.spT (.lf 9763313 9763313) (.lf 12254745 12254745))) (.spC (.spT (.lf 14758765 14758765) (.lf 15765117 16223920)) (.spT (.lf 14746177 14746177) (.lf 15757427 16216229))))) (.spC (.spT (.lf 21007685 21007685) (.lf 25991629 25991629)) (.spT (.lf 20981307 20981307) (.lf 25964383 25964383)))) (.spT (.spC (.spT (.spC (.spT (.lf 9751200 9751200) (.lf 12242423 12242423)) (.spT (.lf 9739134 9739134) (.lf 12230153 12230153))) (.spC (.spT (.lf 14733645 14733645) (.lf 15742790 16199693)) (.spT (.lf 14721171 14721171) (.lf 15727432 16184335)))) (.spT (.spC (.spT (.lf 9727117 9727117) (.lf 12217935 12217935)) (.spT (.lf 9715148 9715148) (.lf 12205770 12205770))) (.spC (.spT (.lf 14708754 14708754) (.lf 15722795 16174177)) (.spT (.lf 14696392 14696392) (.lf 15707441 16166500))))) (.spC (.spT (.lf 20955202 20955202) (.lf 25937442 25937442)) (.spT (.lf 20929365 20929365) (.lf 25910804 25910804))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9703226 9703226) (.lf 12193656 12193656)) (.spT (.lf 9691351 9691351) (.lf 12181594 12181594))) (.spC (.spT (.lf 14684086 14684086) (.lf 15696811 16143357)) (.spT (.lf 14671836 14671836) (.lf 15681497 16135700)))) (.spT (.spC (.spT (.lf 9679524 9679524) (.lf 12169583 12169583)) (.spT (.lf 9667743 9667743) (.lf 12157622 12157622))) (.spC (.spT (.lf 14659641 14659641) (.lf 15669272 16120807)) (.spT (.lf 14647501 14647501) (.lf 15661625 16113160))))) (.spC (.spT (.lf 20903794 20903794) (.lf 25884466 25884466)) (.spT (.lf 20878486 20878486) (.lf 25858423 25858423)))) (.spT (.spC (.spT (.spC (.spT (.lf 9656009 9656009) (.lf 12145712 12145712)) (.spT (.lf 9644320 9644320) (.lf 12133853 12133853))) (.spC (.spT (.lf 14635416 14635416) (.lf 15646274 16093229)) (.spT (.lf 14623385 14623385) (.lf 15638638 16085593)))) (.spT (.spC (.spT (.lf 9632678 9632678) (.lf 12122043 12122043)) (.spT (.lf 9621082 9621082) (.lf 12110283 12110283))) (.spC (.spT (.lf 14611408 14611408) (.lf 15623455 16070275)) (.spT (.lf 14599485 14599485) (.lf 15615834 16062653))))) (.spC (.spT (.lf 20853438 20853438) (.lf 25832673 25832673)) (.spT (.lf 20828646 20828646) (.lf 25807212 25807212)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41811606 41811606) (.lf 52929649 52929649)) (.spT (.lf 41665844 41665844) (.lf 52759641 52759641))) (.spT (.spC (.lf 40896679 42037519) (.lf 40896679 42037519)) (.lf 52509996 52509996))) (.spC (.spT (.spC (.lf 40573379 41737851) (.lf 40573379 41737851)) (.lf 52186819 52186819)) (.spT (.spC (.lf 40291669 41412259) (.lf 40291669 41412259)) (.lf 51874268 51874268)))) (.spC (.spC (.spT (.spC (.lf 40037038 41159300) (.lf 40037038 41159300)) (.lf 51571887 51571887)) (.spT (.spC (.lf 39803131 40926431) (.lf 39803131 40926431)) (.lf 51279246 51279246))) (.spC (.spT (.spC (.lf 39570643 40695102) (.lf 39570643 40695102)) (.lf 50995939 50995939)) (.spT (.spC (.lf 39320317 40467748) (.lf 39320317 40467748)) (.lf 50721583 50721583))))) (.spC (.spC (.spC (.spT (.spC (.lf 39085155 40234061) (.lf 39085155 40234061)) (.lf 50455815 50455815)) (.spT (.spC (.lf 38899936 40006602) (.lf 38899936 40006602)) (.lf 50198293 50198293))) (.spC (.spT (.spC (.lf 38667741 39775246) (.lf 38667741 39775246)) (.lf 49948690 49948690)) (.spT (.spC (.lf 38441834 39550342) (.lf 38441834 39550342)) (.lf 49706700 49706700)))) (.spC (.spC (.spT (.spC (.lf 38273300 39382557) (.lf 38273300 39382557)) (.lf 49472031 49472031)) (.spT (.spC (.lf 38068231 39178399) (.lf 38068231 39178399)) (.lf 49244404 49244404))) (.spC (.spT (.spC (.lf 37901354 39012262) (.lf 37901354 39012262)) (.lf 49023559 49023559)) (.spT (.spC (.lf 37716739 38828467) (.lf 37716739 38828467)) (.lf 48809243 48809243)))))) = true) :=
  ⟨c4_B0c_sub_99, c4_B0c_sub_100, c4_B0c_sub_101⟩
