-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P02_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:20:42.97768+00:00
-- url     : https://prove2.me/submissions/e473aa26-6f68-43e1-b8ed-bde9dfab89e8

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_43_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209532997567840431909780848640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10978193 10978193) (.lf 12055012 12234315)) (.spT (.lf 10956751 10956751) (.lf 12031444 12210747))) (.lf 16808688 16808688)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_43_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209532997567840431909780848640, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10935418 10935418) (.lf 12013888 12193287)) (.spT (.lf 10914193 10914193) (.lf 11996264 12175663))) (.lf 16770400 16770400)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_43_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21481672 21481672) (.lf 23614923 24021534)) (.spT (.lf 21446886 21446886) (.lf 23580347 23975433))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_43_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209552340380954265976576147456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10893076 10893076) (.lf 11976988 12149826)) (.spT (.lf 10872064 10872064) (.lf 11959418 12132256))) (.lf 16732533 16732533)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_43_p4 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209552340380954265976576147456, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10851159 10851159) (.lf 11938769 12104679)) (.spT (.lf 10830358 10830358) (.lf 11915497 12087225))) (.lf 16695079 16695079)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_43_p5 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21412513 21412513) (.lf 23545851 23954362)) (.spT (.lf 21378546 21378546) (.lf 23522879 23919905))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_43_p6 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209571683194068100043371446272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10809662 10809662) (.lf 11898000 12066841)) (.spT (.lf 10789068 10789068) (.lf 11874807 12043648))) (.lf 16658034 16658034)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_43_p7 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209571683194068100043371446272, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10768578 10768578) (.lf 11857398 12026346)) (.spT (.lf 10748189 10748189) (.lf 11834261 12003209))) (.lf 16621390 16621390)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_43_p8 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21344979 21344979) (.lf 23490811 23887463)) (.spT (.lf 21311806 21311806) (.lf 23456435 23853086))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_43_p9 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209591026007181934110166745088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10727901 10727901) (.lf 11815161 11987919)) (.spT (.lf 10707713 10707713) (.lf 11792084 11964842))) (.lf 16585142 16585142)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_43_p10 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209591026007181934110166745088, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10687624 10687624) (.lf 11774847 11947697)) (.spT (.lf 10667635 10667635) (.lf 11763337 11930432))) (.lf 16549284 16549284)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_43_p11 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21279021 21279021) (.lf 23424495 23829885)) (.spT (.lf 21246617 21246617) (.lf 23401620 23795572))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_43 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10978193 10978193) (.lf 12055012 12234315)) (.spT (.lf 10956751 10956751) (.lf 12031444 12210747))) (.lf 16808688 16808688)) (.spT (.spC (.spT (.lf 10935418 10935418) (.lf 12013888 12193287)) (.spT (.lf 10914193 10914193) (.lf 11996264 12175663))) (.lf 16770400 16770400))) (.spC (.spT (.lf 21481672 21481672) (.lf 23614923 24021534)) (.spT (.lf 21446886 21446886) (.lf 23580347 23975433)))) (.spT (.spC (.spT (.spC (.spT (.lf 10893076 10893076) (.lf 11976988 12149826)) (.spT (.lf 10872064 10872064) (.lf 11959418 12132256))) (.lf 16732533 16732533)) (.spT (.spC (.spT (.lf 10851159 10851159) (.lf 11938769 12104679)) (.spT (.lf 10830358 10830358) (.lf 11915497 12087225))) (.lf 16695079 16695079))) (.spC (.spT (.lf 21412513 21412513) (.lf 23545851 23954362)) (.spT (.lf 21378546 21378546) (.lf 23522879 23919905))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10809662 10809662) (.lf 11898000 12066841)) (.spT (.lf 10789068 10789068) (.lf 11874807 12043648))) (.lf 16658034 16658034)) (.spT (.spC (.spT (.lf 10768578 10768578) (.lf 11857398 12026346)) (.spT (.lf 10748189 10748189) (.lf 11834261 12003209))) (.lf 16621390 16621390))) (.spC (.spT (.lf 21344979 21344979) (.lf 23490811 23887463)) (.spT (.lf 21311806 21311806) (.lf 23456435 23853086)))) (.spT (.spC (.spT (.spC (.spT (.lf 10727901 10727901) (.lf 11815161 11987919)) (.spT (.lf 10707713 10707713) (.lf 11792084 11964842))) (.lf 16585142 16585142)) (.spT (.spC (.spT (.lf 10687624 10687624) (.lf 11774847 11947697)) (.spT (.lf 10667635 10667635) (.lf 11763337 11930432))) (.lf 16549284 16549284))) (.spC (.spT (.lf 21279021 21279021) (.lf 23424495 23829885)) (.spT (.lf 21246617 21246617) (.lf 23401620 23795572)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209532997567840431909780848640, 0, true⟩) (by decide +kernel) c4_B0b_sub_43_p0 c4_B0b_sub_43_p1) c4_B0b_sub_43_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209552340380954265976576147456, 0, true⟩) (by decide +kernel) c4_B0b_sub_43_p3 c4_B0b_sub_43_p4) c4_B0b_sub_43_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209571683194068100043371446272, 0, true⟩) (by decide +kernel) c4_B0b_sub_43_p6 c4_B0b_sub_43_p7) c4_B0b_sub_43_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209591026007181934110166745088, 0, true⟩) (by decide +kernel) c4_B0b_sub_43_p9 c4_B0b_sub_43_p10) c4_B0b_sub_43_p11)))

private theorem c4_B0b_sub_44_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209610368820295768176962043904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10647743 10647743) (.lf 11738560 11906205)) (.spT (.lf 10627949 10627949) (.lf 11721339 11888985))) (.lf 16513809 16513809)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_44_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209610368820295768176962043904, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10608251 10608251) (.lf 11698546 11866319)) (.spT (.lf 10588649 10588649) (.lf 11675653 11843425))) (.lf 16478713 16478713)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_44_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21214590 21214590) (.lf 23356120 23763489)) (.spT (.lf 21182933 21182933) (.lf 23333334 23729309))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_44_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209629711633409602243757342720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10569142 10569142) (.lf 11660934 11826780)) (.spT (.lf 10549730 10549730) (.lf 11643886 11809732))) (.lf 16443989 16443989)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_44_p4 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209629711633409602243757342720, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10530411 10530411) (.lf 11626804 11792777)) (.spT (.lf 10511186 10511186) (.lf 11604140 11770113))) (.lf 16409632 16409632)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_44_p5 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21151641 21151641) (.lf 23312833 23708456)) (.spT (.lf 21120708 21120708) (.lf 23278716 23674339))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_44_p6 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209649054446523436310552641536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10492053 10492053) (.lf 11585276 11752790)) (.spT (.lf 10473011 10473011) (.lf 11568314 11735827))) (.lf 16375637 16375637)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_44_p7 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209649054446523436310552641536, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10454061 10454061) (.lf 11551406 11713371)) (.spT (.lf 10435201 10435201) (.lf 11528845 11696450))) (.lf 16341998 16341998)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_44_p8 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21090129 21090129) (.lf 23246983 23640014)) (.spT (.lf 21059900 21059900) (.lf 23224280 23617312))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_44_p9 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209668397259637270377347940352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10416431 10416431) (.lf 11511976 11677642)) (.spT (.lf 10397751 10397751) (.lf 11500723 11660762))) (.lf 16308710 16308710)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_44_p10 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209668397259637270377347940352, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10379158 10379158) (.lf 11478266 11644041)) (.spT (.lf 10360654 10360654) (.lf 11467046 11627211))) (.lf 16275768 16275768)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_44_p11 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21030014 21030014) (.lf 23190266 23585179)) (.spT (.lf 21000466 21000466) (.lf 23167641 23562554))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_44 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10647743 10647743) (.lf 11738560 11906205)) (.spT (.lf 10627949 10627949) (.lf 11721339 11888985))) (.lf 16513809 16513809)) (.spT (.spC (.spT (.lf 10608251 10608251) (.lf 11698546 11866319)) (.spT (.lf 10588649 10588649) (.lf 11675653 11843425))) (.lf 16478713 16478713))) (.spC (.spT (.lf 21214590 21214590) (.lf 23356120 23763489)) (.spT (.lf 21182933 21182933) (.lf 23333334 23729309)))) (.spT (.spC (.spT (.spC (.spT (.lf 10569142 10569142) (.lf 11660934 11826780)) (.spT (.lf 10549730 10549730) (.lf 11643886 11809732))) (.lf 16443989 16443989)) (.spT (.spC (.spT (.lf 10530411 10530411) (.lf 11626804 11792777)) (.spT (.lf 10511186 10511186) (.lf 11604140 11770113))) (.lf 16409632 16409632))) (.spC (.spT (.lf 21151641 21151641) (.lf 23312833 23708456)) (.spT (.lf 21120708 21120708) (.lf 23278716 23674339))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10492053 10492053) (.lf 11585276 11752790)) (.spT (.lf 10473011 10473011) (.lf 11568314 11735827))) (.lf 16375637 16375637)) (.spT (.spC (.spT (.lf 10454061 10454061) (.lf 11551406 11713371)) (.spT (.lf 10435201 10435201) (.lf 11528845 11696450))) (.lf 16341998 16341998))) (.spC (.spT (.lf 21090129 21090129) (.lf 23246983 23640014)) (.spT (.lf 21059900 21059900) (.lf 23224280 23617312)))) (.spT (.spC (.spT (.spC (.spT (.lf 10416431 10416431) (.lf 11511976 11677642)) (.spT (.lf 10397751 10397751) (.lf 11500723 11660762))) (.lf 16308710 16308710)) (.spT (.spC (.spT (.lf 10379158 10379158) (.lf 11478266 11644041)) (.spT (.lf 10360654 10360654) (.lf 11467046 11627211))) (.lf 16275768 16275768))) (.spC (.spT (.lf 21030014 21030014) (.lf 23190266 23585179)) (.spT (.lf 21000466 21000466) (.lf 23167641 23562554)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209610368820295768176962043904, 0, true⟩) (by decide +kernel) c4_B0b_sub_44_p0 c4_B0b_sub_44_p1) c4_B0b_sub_44_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209629711633409602243757342720, 0, true⟩) (by decide +kernel) c4_B0b_sub_44_p3 c4_B0b_sub_44_p4) c4_B0b_sub_44_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209649054446523436310552641536, 0, true⟩) (by decide +kernel) c4_B0b_sub_44_p6 c4_B0b_sub_44_p7) c4_B0b_sub_44_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209668397259637270377347940352, 0, true⟩) (by decide +kernel) c4_B0b_sub_44_p9 c4_B0b_sub_44_p10) c4_B0b_sub_44_p11)))

private theorem c4_B0b_sub_45_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209687740072751104444143239168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10342236 10342236) (.lf 11442853 11603567)) (.spT (.lf 10323906 10323906) (.lf 11420460 11581174))) (.lf 16243167 16243167)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_45_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209687740072751104444143239168, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10305661 10305661) (.lf 11405836 11568876)) (.spT (.lf 10287502 10287502) (.lf 11389152 11552193))) (.lf 16210903 16210903)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_45_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20971253 20971253) (.lf 23147469 23533149)) (.spT (.lf 20942368 20942368) (.lf 23113578 23510555))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_45_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209707082885864938510938537984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10269428 10269428) (.lf 11366938 11532490)) (.spT (.lf 10251438 10251438) (.lf 11355848 11515855))) (.lf 16178970 16178970)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_45_p4 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209707082885864938510938537984, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10233531 10233531) (.lf 11339173 11500438)) (.spT (.lf 10215708 10215708) (.lf 11322579 11478313))) (.lf 16147364 16147364)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_45_p5 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20913808 20913808) (.lf 23091022 23478512)) (.spT (.lf 20885567 20885567) (.lf 23057247 23444737))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_45_p6 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209726425698978772577733836800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10197966 10197966) (.lf 11307360 11463589)) (.spT (.lf 10180307 10180307) (.lf 11285297 11447042))) (.lf 16116080 16116080)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_45_p7 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209726425698978772577733836800, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10162729 10162729) (.lf 11269708 11429490)) (.spT (.lf 10145232 10145232) (.lf 11253232 11413014))) (.lf 16085113 16085113)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_45_p8 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20857642 20857642) (.lf 23038866 23421824)) (.spT (.lf 20830027 20830027) (.lf 23016356 23399315))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_45_p9 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209745768512092606644529135616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10127816 10127816) (.lf 11236742 11391405)) (.spT (.lf 10110478 10110478) (.lf 11220306 11374969))) (.lf 16054460 16054460)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_45_p10 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209745768512092606644529135616, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10093220 10093220) (.lf 11203883 11355208)) (.spT (.lf 10076041 10076041) (.lf 11187488 11344277))) (.lf 16024115 16024115)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_45_p11 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20802718 20802718) (.lf 22982690 23365373)) (.spT (.lf 20775710 20775710) (.lf 22960246 23342929))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_45 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10342236 10342236) (.lf 11442853 11603567)) (.spT (.lf 10323906 10323906) (.lf 11420460 11581174))) (.lf 16243167 16243167)) (.spT (.spC (.spT (.lf 10305661 10305661) (.lf 11405836 11568876)) (.spT (.lf 10287502 10287502) (.lf 11389152 11552193))) (.lf 16210903 16210903))) (.spC (.spT (.lf 20971253 20971253) (.lf 23147469 23533149)) (.spT (.lf 20942368 20942368) (.lf 23113578 23510555)))) (.spT (.spC (.spT (.spC (.spT (.lf 10269428 10269428) (.lf 11366938 11532490)) (.spT (.lf 10251438 10251438) (.lf 11355848 11515855))) (.lf 16178970 16178970)) (.spT (.spC (.spT (.lf 10233531 10233531) (.lf 11339173 11500438)) (.spT (.lf 10215708 10215708) (.lf 11322579 11478313))) (.lf 16147364 16147364))) (.spC (.spT (.lf 20913808 20913808) (.lf 23091022 23478512)) (.spT (.lf 20885567 20885567) (.lf 23057247 23444737))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10197966 10197966) (.lf 11307360 11463589)) (.spT (.lf 10180307 10180307) (.lf 11285297 11447042))) (.lf 16116080 16116080)) (.spT (.spC (.spT (.lf 10162729 10162729) (.lf 11269708 11429490)) (.spT (.lf 10145232 10145232) (.lf 11253232 11413014))) (.lf 16085113 16085113))) (.spC (.spT (.lf 20857642 20857642) (.lf 23038866 23421824)) (.spT (.lf 20830027 20830027) (.lf 23016356 23399315)))) (.spT (.spC (.spT (.spC (.spT (.lf 10127816 10127816) (.lf 11236742 11391405)) (.spT (.lf 10110478 10110478) (.lf 11220306 11374969))) (.lf 16054460 16054460)) (.spT (.spC (.spT (.lf 10093220 10093220) (.lf 11203883 11355208)) (.spT (.lf 10076041 10076041) (.lf 11187488 11344277))) (.lf 16024115 16024115))) (.spC (.spT (.lf 20802718 20802718) (.lf 22982690 23365373)) (.spT (.lf 20775710 20775710) (.lf 22960246 23342929)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209687740072751104444143239168, 0, true⟩) (by decide +kernel) c4_B0b_sub_45_p0 c4_B0b_sub_45_p1) c4_B0b_sub_45_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209707082885864938510938537984, 0, true⟩) (by decide +kernel) c4_B0b_sub_45_p3 c4_B0b_sub_45_p4) c4_B0b_sub_45_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209726425698978772577733836800, 0, true⟩) (by decide +kernel) c4_B0b_sub_45_p6 c4_B0b_sub_45_p7) c4_B0b_sub_45_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209745768512092606644529135616, 0, true⟩) (by decide +kernel) c4_B0b_sub_45_p9 c4_B0b_sub_45_p10) c4_B0b_sub_45_p11)))

private theorem c4_B0b_sub_46_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209765111325206440711324434432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10058939 10058939) (.lf 11166552 11320231)) (.spT (.lf 10041915 10041915) (.lf 11155668 11309347))) (.lf 15994075 15994075)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_46_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209765111325206440711324434432, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10024968 10024968) (.lf 11133837 11287639)) (.spT (.lf 10008097 10008097) (.lf 11122985 11276788))) (.lf 15964335 15964335)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_46_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20749001 20749001) (.lf 22937990 23311521)) (.spT (.lf 20722585 20722585) (.lf 22915612 23289142))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_46_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209784454138320274778119733248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9991302 9991302) (.lf 11102335 11260770)) (.spT (.lf 9974583 9974583) (.lf 11086096 11239117))) (.lf 15934891 15934891)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_46_p4 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209784454138320274778119733248, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9957938 9957938) (.lf 11069909 11227279)) (.spT (.lf 9941368 9941368) (.lf 11053702 11211071))) (.lf 15905740 15905740)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_46_p5 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20696458 20696458) (.lf 22882076 23261631)) (.spT (.lf 20670616 20670616) (.lf 22870920 23239318))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_46_p6 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209803796951434108844915032064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9924872 9924872) (.lf 11037491 11191074)) (.spT (.lf 9908449 9908449) (.lf 11021315 11174898))) (.lf 15876877 15876877)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_46_p7 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209803796951434108844915032064, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9892099 9892099) (.lf 11005231 11158902)) (.spT (.lf 9875822 9875822) (.lf 10994473 11148144))) (.lf 15848297 15848297)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_46_p8 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20645057 20645057) (.lf 22841347 23214407)) (.spT (.lf 20619774 20619774) (.lf 22819041 23192101))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_46_p9 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209823139764547942911710330880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9859616 9859616) (.lf 10978394 11130040)) (.spT (.lf 9843482 9843482) (.lf 10962289 11108566))) (.lf 15819999 15819999)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_46_p10 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209823139764547942911710330880, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9827419 9827419) (.lf 10946249 11097982)) (.spT (.lf 9811427 9811427) (.lf 10935538 11081917))) (.lf 15791977 15791977)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_46_p11 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20594766 20594766) (.lf 22796789 23171921)) (.spT (.lf 20570027 20570027) (.lf 22763412 23149670))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_46 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10058939 10058939) (.lf 11166552 11320231)) (.spT (.lf 10041915 10041915) (.lf 11155668 11309347))) (.lf 15994075 15994075)) (.spT (.spC (.spT (.lf 10024968 10024968) (.lf 11133837 11287639)) (.spT (.lf 10008097 10008097) (.lf 11122985 11276788))) (.lf 15964335 15964335))) (.spC (.spT (.lf 20749001 20749001) (.lf 22937990 23311521)) (.spT (.lf 20722585 20722585) (.lf 22915612 23289142)))) (.spT (.spC (.spT (.spC (.spT (.lf 9991302 9991302) (.lf 11102335 11260770)) (.spT (.lf 9974583 9974583) (.lf 11086096 11239117))) (.lf 15934891 15934891)) (.spT (.spC (.spT (.lf 9957938 9957938) (.lf 11069909 11227279)) (.spT (.lf 9941368 9941368) (.lf 11053702 11211071))) (.lf 15905740 15905740))) (.spC (.spT (.lf 20696458 20696458) (.lf 22882076 23261631)) (.spT (.lf 20670616 20670616) (.lf 22870920 23239318))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9924872 9924872) (.lf 11037491 11191074)) (.spT (.lf 9908449 9908449) (.lf 11021315 11174898))) (.lf 15876877 15876877)) (.spT (.spC (.spT (.lf 9892099 9892099) (.lf 11005231 11158902)) (.spT (.lf 9875822 9875822) (.lf 10994473 11148144))) (.lf 15848297 15848297))) (.spC (.spT (.lf 20645057 20645057) (.lf 22841347 23214407)) (.spT (.lf 20619774 20619774) (.lf 22819041 23192101)))) (.spT (.spC (.spT (.spC (.spT (.lf 9859616 9859616) (.lf 10978394 11130040)) (.spT (.lf 9843482 9843482) (.lf 10962289 11108566))) (.lf 15819999 15819999)) (.spT (.spC (.spT (.lf 9827419 9827419) (.lf 10946249 11097982)) (.spT (.lf 9811427 9811427) (.lf 10935538 11081917))) (.lf 15791977 15791977))) (.spC (.spT (.lf 20594766 20594766) (.lf 22796789 23171921)) (.spT (.lf 20570027 20570027) (.lf 22763412 23149670)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209765111325206440711324434432, 0, true⟩) (by decide +kernel) c4_B0b_sub_46_p0 c4_B0b_sub_46_p1) c4_B0b_sub_46_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209784454138320274778119733248, 0, true⟩) (by decide +kernel) c4_B0b_sub_46_p3 c4_B0b_sub_46_p4) c4_B0b_sub_46_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209803796951434108844915032064, 0, true⟩) (by decide +kernel) c4_B0b_sub_46_p6 c4_B0b_sub_46_p7) c4_B0b_sub_46_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209823139764547942911710330880, 0, true⟩) (by decide +kernel) c4_B0b_sub_46_p9 c4_B0b_sub_46_p10) c4_B0b_sub_46_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10978193 10978193) (.lf 12055012 12234315)) (.spT (.lf 10956751 10956751) (.lf 12031444 12210747))) (.lf 16808688 16808688)) (.spT (.spC (.spT (.lf 10935418 10935418) (.lf 12013888 12193287)) (.spT (.lf 10914193 10914193) (.lf 11996264 12175663))) (.lf 16770400 16770400))) (.spC (.spT (.lf 21481672 21481672) (.lf 23614923 24021534)) (.spT (.lf 21446886 21446886) (.lf 23580347 23975433)))) (.spT (.spC (.spT (.spC (.spT (.lf 10893076 10893076) (.lf 11976988 12149826)) (.spT (.lf 10872064 10872064) (.lf 11959418 12132256))) (.lf 16732533 16732533)) (.spT (.spC (.spT (.lf 10851159 10851159) (.lf 11938769 12104679)) (.spT (.lf 10830358 10830358) (.lf 11915497 12087225))) (.lf 16695079 16695079))) (.spC (.spT (.lf 21412513 21412513) (.lf 23545851 23954362)) (.spT (.lf 21378546 21378546) (.lf 23522879 23919905))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10809662 10809662) (.lf 11898000 12066841)) (.spT (.lf 10789068 10789068) (.lf 11874807 12043648))) (.lf 16658034 16658034)) (.spT (.spC (.spT (.lf 10768578 10768578) (.lf 11857398 12026346)) (.spT (.lf 10748189 10748189) (.lf 11834261 12003209))) (.lf 16621390 16621390))) (.spC (.spT (.lf 21344979 21344979) (.lf 23490811 23887463)) (.spT (.lf 21311806 21311806) (.lf 23456435 23853086)))) (.spT (.spC (.spT (.spC (.spT (.lf 10727901 10727901) (.lf 11815161 11987919)) (.spT (.lf 10707713 10707713) (.lf 11792084 11964842))) (.lf 16585142 16585142)) (.spT (.spC (.spT (.lf 10687624 10687624) (.lf 11774847 11947697)) (.spT (.lf 10667635 10667635) (.lf 11763337 11930432))) (.lf 16549284 16549284))) (.spC (.spT (.lf 21279021 21279021) (.lf 23424495 23829885)) (.spT (.lf 21246617 21246617) (.lf 23401620 23795572)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10647743 10647743) (.lf 11738560 11906205)) (.spT (.lf 10627949 10627949) (.lf 11721339 11888985))) (.lf 16513809 16513809)) (.spT (.spC (.spT (.lf 10608251 10608251) (.lf 11698546 11866319)) (.spT (.lf 10588649 10588649) (.lf 11675653 11843425))) (.lf 16478713 16478713))) (.spC (.spT (.lf 21214590 21214590) (.lf 23356120 23763489)) (.spT (.lf 21182933 21182933) (.lf 23333334 23729309)))) (.spT (.spC (.spT (.spC (.spT (.lf 10569142 10569142) (.lf 11660934 11826780)) (.spT (.lf 10549730 10549730) (.lf 11643886 11809732))) (.lf 16443989 16443989)) (.spT (.spC (.spT (.lf 10530411 10530411) (.lf 11626804 11792777)) (.spT (.lf 10511186 10511186) (.lf 11604140 11770113))) (.lf 16409632 16409632))) (.spC (.spT (.lf 21151641 21151641) (.lf 23312833 23708456)) (.spT (.lf 21120708 21120708) (.lf 23278716 23674339))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10492053 10492053) (.lf 11585276 11752790)) (.spT (.lf 10473011 10473011) (.lf 11568314 11735827))) (.lf 16375637 16375637)) (.spT (.spC (.spT (.lf 10454061 10454061) (.lf 11551406 11713371)) (.spT (.lf 10435201 10435201) (.lf 11528845 11696450))) (.lf 16341998 16341998))) (.spC (.spT (.lf 21090129 21090129) (.lf 23246983 23640014)) (.spT (.lf 21059900 21059900) (.lf 23224280 23617312)))) (.spT (.spC (.spT (.spC (.spT (.lf 10416431 10416431) (.lf 11511976 11677642)) (.spT (.lf 10397751 10397751) (.lf 11500723 11660762))) (.lf 16308710 16308710)) (.spT (.spC (.spT (.lf 10379158 10379158) (.lf 11478266 11644041)) (.spT (.lf 10360654 10360654) (.lf 11467046 11627211))) (.lf 16275768 16275768))) (.spC (.spT (.lf 21030014 21030014) (.lf 23190266 23585179)) (.spT (.lf 21000466 21000466) (.lf 23167641 23562554)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10342236 10342236) (.lf 11442853 11603567)) (.spT (.lf 10323906 10323906) (.lf 11420460 11581174))) (.lf 16243167 16243167)) (.spT (.spC (.spT (.lf 10305661 10305661) (.lf 11405836 11568876)) (.spT (.lf 10287502 10287502) (.lf 11389152 11552193))) (.lf 16210903 16210903))) (.spC (.spT (.lf 20971253 20971253) (.lf 23147469 23533149)) (.spT (.lf 20942368 20942368) (.lf 23113578 23510555)))) (.spT (.spC (.spT (.spC (.spT (.lf 10269428 10269428) (.lf 11366938 11532490)) (.spT (.lf 10251438 10251438) (.lf 11355848 11515855))) (.lf 16178970 16178970)) (.spT (.spC (.spT (.lf 10233531 10233531) (.lf 11339173 11500438)) (.spT (.lf 10215708 10215708) (.lf 11322579 11478313))) (.lf 16147364 16147364))) (.spC (.spT (.lf 20913808 20913808) (.lf 23091022 23478512)) (.spT (.lf 20885567 20885567) (.lf 23057247 23444737))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10197966 10197966) (.lf 11307360 11463589)) (.spT (.lf 10180307 10180307) (.lf 11285297 11447042))) (.lf 16116080 16116080)) (.spT (.spC (.spT (.lf 10162729 10162729) (.lf 11269708 11429490)) (.spT (.lf 10145232 10145232) (.lf 11253232 11413014))) (.lf 16085113 16085113))) (.spC (.spT (.lf 20857642 20857642) (.lf 23038866 23421824)) (.spT (.lf 20830027 20830027) (.lf 23016356 23399315)))) (.spT (.spC (.spT (.spC (.spT (.lf 10127816 10127816) (.lf 11236742 11391405)) (.spT (.lf 10110478 10110478) (.lf 11220306 11374969))) (.lf 16054460 16054460)) (.spT (.spC (.spT (.lf 10093220 10093220) (.lf 11203883 11355208)) (.spT (.lf 10076041 10076041) (.lf 11187488 11344277))) (.lf 16024115 16024115))) (.spC (.spT (.lf 20802718 20802718) (.lf 22982690 23365373)) (.spT (.lf 20775710 20775710) (.lf 22960246 23342929)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10058939 10058939) (.lf 11166552 11320231)) (.spT (.lf 10041915 10041915) (.lf 11155668 11309347))) (.lf 15994075 15994075)) (.spT (.spC (.spT (.lf 10024968 10024968) (.lf 11133837 11287639)) (.spT (.lf 10008097 10008097) (.lf 11122985 11276788))) (.lf 15964335 15964335))) (.spC (.spT (.lf 20749001 20749001) (.lf 22937990 23311521)) (.spT (.lf 20722585 20722585) (.lf 22915612 23289142)))) (.spT (.spC (.spT (.spC (.spT (.lf 9991302 9991302) (.lf 11102335 11260770)) (.spT (.lf 9974583 9974583) (.lf 11086096 11239117))) (.lf 15934891 15934891)) (.spT (.spC (.spT (.lf 9957938 9957938) (.lf 11069909 11227279)) (.spT (.lf 9941368 9941368) (.lf 11053702 11211071))) (.lf 15905740 15905740))) (.spC (.spT (.lf 20696458 20696458) (.lf 22882076 23261631)) (.spT (.lf 20670616 20670616) (.lf 22870920 23239318))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9924872 9924872) (.lf 11037491 11191074)) (.spT (.lf 9908449 9908449) (.lf 11021315 11174898))) (.lf 15876877 15876877)) (.spT (.spC (.spT (.lf 9892099 9892099) (.lf 11005231 11158902)) (.spT (.lf 9875822 9875822) (.lf 10994473 11148144))) (.lf 15848297 15848297))) (.spC (.spT (.lf 20645057 20645057) (.lf 22841347 23214407)) (.spT (.lf 20619774 20619774) (.lf 22819041 23192101)))) (.spT (.spC (.spT (.spC (.spT (.lf 9859616 9859616) (.lf 10978394 11130040)) (.spT (.lf 9843482 9843482) (.lf 10962289 11108566))) (.lf 15819999 15819999)) (.spT (.spC (.spT (.lf 9827419 9827419) (.lf 10946249 11097982)) (.spT (.lf 9811427 9811427) (.lf 10935538 11081917))) (.lf 15791977 15791977))) (.spC (.spT (.lf 20594766 20594766) (.lf 22796789 23171921)) (.spT (.lf 20570027 20570027) (.lf 22763412 23149670)))))) = true) :=
  ⟨c4_B0b_sub_43, c4_B0b_sub_44, c4_B0b_sub_45, c4_B0b_sub_46⟩
