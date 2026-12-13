-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P03_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:10:53.22292+00:00
-- url     : https://prove2.me/submissions/38554fb6-6aa2-4674-8da5-d4f3d10dd187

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

private theorem c4_B0c_sub_62_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210935351518593401752440012800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12482909 12482909) (.lf 13588794 13942871)) (.spT (.lf 12456331 12456331) (.lf 13555634 13909711))) (.lf 18885187 18885187)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_62_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210935351518593401752440012800, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12429905 12429905) (.lf 13535758 13890058)) (.spT (.lf 12403632 12403632) (.lf 13515921 13856996))) (.lf 18839281 18839281)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_62_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24017656 24017656) (.lf 26206890 26951593)) (.spT (.lf 23977305 23977305) (.lf 26168557 26913260))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_62_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210974037144821069886030610432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12377509 12377509) (.lf 13484553 13829351)) (.spT (.lf 12351536 12351536) (.lf 13458293 13809656))) (.lf 18793962 18793962)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_62_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210974037144821069886030610432, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12325711 12325711) (.lf 13445086 13790106)) (.spT (.lf 12300032 12300032) (.lf 13412357 13757377))) (.lf 18749220 18749220)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_62_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23937528 23937528) (.lf 26133145 26866907)) (.spT (.lf 23898313 23898313) (.lf 26107650 26841411))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_62_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211012722771048738019621208064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12274499 12274499) (.lf 13390967 13736766)) (.spT (.lf 12249110 12249110) (.lf 13364864 13710662))) (.lf 18705045 18705045)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_62_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211012722771048738019621208064, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12223865 12223865) (.lf 13338777 13683506)) (.spT (.lf 12198761 12198761) (.lf 13319247 13657466))) (.lf 18661428 18661428)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_62_p8 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23859652 23859652) (.lf 26072311 26805592)) (.spT (.lf 23821535 23821535) (.lf 26034138 26767418))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_62_p9 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211051408397276406153211805696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12173797 12173797) (.lf 13291402 13631663)) (.spT (.lf 12148974 12148974) (.lf 13265443 13612193))) (.lf 18618360 18618360)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_62_p10 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211051408397276406153211805696, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12124288 12124288) (.lf 13246068 13585324)) (.spT (.lf 12099740 12099740) (.lf 13226655 13565912))) (.lf 18575830 18575830)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_62_p11 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23783953 23783953) (.lf 25998804 26731446)) (.spT (.lf 23746896 23746896) (.lf 25973415 26706056))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_62 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12482909 12482909) (.lf 13588794 13942871)) (.spT (.lf 12456331 12456331) (.lf 13555634 13909711))) (.lf 18885187 18885187)) (.spT (.spC (.spT (.lf 12429905 12429905) (.lf 13535758 13890058)) (.spT (.lf 12403632 12403632) (.lf 13515921 13856996))) (.lf 18839281 18839281))) (.spC (.spT (.lf 24017656 24017656) (.lf 26206890 26951593)) (.spT (.lf 23977305 23977305) (.lf 26168557 26913260)))) (.spT (.spC (.spT (.spC (.spT (.lf 12377509 12377509) (.lf 13484553 13829351)) (.spT (.lf 12351536 12351536) (.lf 13458293 13809656))) (.lf 18793962 18793962)) (.spT (.spC (.spT (.lf 12325711 12325711) (.lf 13445086 13790106)) (.spT (.lf 12300032 12300032) (.lf 13412357 13757377))) (.lf 18749220 18749220))) (.spC (.spT (.lf 23937528 23937528) (.lf 26133145 26866907)) (.spT (.lf 23898313 23898313) (.lf 26107650 26841411))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12274499 12274499) (.lf 13390967 13736766)) (.spT (.lf 12249110 12249110) (.lf 13364864 13710662))) (.lf 18705045 18705045)) (.spT (.spC (.spT (.lf 12223865 12223865) (.lf 13338777 13683506)) (.spT (.lf 12198761 12198761) (.lf 13319247 13657466))) (.lf 18661428 18661428))) (.spC (.spT (.lf 23859652 23859652) (.lf 26072311 26805592)) (.spT (.lf 23821535 23821535) (.lf 26034138 26767418)))) (.spT (.spC (.spT (.spC (.spT (.lf 12173797 12173797) (.lf 13291402 13631663)) (.spT (.lf 12148974 12148974) (.lf 13265443 13612193))) (.lf 18618360 18618360)) (.spT (.spC (.spT (.lf 12124288 12124288) (.lf 13246068 13585324)) (.spT (.lf 12099740 12099740) (.lf 13226655 13565912))) (.lf 18575830 18575830))) (.spC (.spT (.lf 23783953 23783953) (.lf 25998804 26731446)) (.spT (.lf 23746896 23746896) (.lf 25973415 26706056)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210935351518593401752440012800, 0, true⟩) (by decide +kernel) c4_B0c_sub_62_p0 c4_B0c_sub_62_p1) c4_B0c_sub_62_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210974037144821069886030610432, 0, true⟩) (by decide +kernel) c4_B0c_sub_62_p3 c4_B0c_sub_62_p4) c4_B0c_sub_62_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211012722771048738019621208064, 0, true⟩) (by decide +kernel) c4_B0c_sub_62_p6 c4_B0c_sub_62_p7) c4_B0c_sub_62_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211051408397276406153211805696, 0, true⟩) (by decide +kernel) c4_B0c_sub_62_p9 c4_B0c_sub_62_p10) c4_B0c_sub_62_p11)))

private theorem c4_B0c_sub_63_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211090094023504074286802403328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12075328 12075328) (.lf 13197682 13530172)) (.spT (.lf 12051051 12051051) (.lf 13171981 13510896))) (.lf 18533830 18533830)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_63_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211090094023504074286802403328, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12026907 12026907) (.lf 13159036 13491743)) (.spT (.lf 12002896 12002896) (.lf 13133410 13466117))) (.lf 18492351 18492351)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_63_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23710356 23710356) (.lf 25926206 26655630)) (.spT (.lf 23674323 23674323) (.lf 25900875 26630299))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_63_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11979017 11979017) (.lf 13105885 13441970)) (.spT (.lf 11955268 11955268) (.lf 13086715 13416410))) (.lf 18451384 18451384)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_63_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11931649 11931649) (.lf 13061171 13391030)) (.spT (.lf 11908158 11908158) (.lf 13042048 13365533))) (.lf 18410921 18410921)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_63_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23638790 23638790) (.lf 25875587 26596967)) (.spT (.lf 23603747 23603747) (.lf 25837721 26559100))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_63_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11884794 11884794) (.lf 13016683 13346052)) (.spT (.lf 11861557 11861557) (.lf 12991260 13320629))) (.lf 18370953 18370953)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_63_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11838445 11838445) (.lf 12978511 13301758)) (.spT (.lf 11815457 11815457) (.lf 12953162 13282747))) (.lf 18331473 18331473)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_63_p8 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23569188 23569188) (.lf 25812592 26523315)) (.spT (.lf 23535103 23535103) (.lf 25774855 26498157))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_63_p9 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11792592 11792592) (.lf 12932751 13260501)) (.spT (.lf 11769850 11769850) (.lf 12907590 13235340))) (.lf 18292472 18292472)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_63_p10 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11747229 11747229) (.lf 12882429 13215332)) (.spT (.lf 11724729 11724729) (.lf 12863595 13190220))) (.lf 18253943 18253943)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_63_p11 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23501485 23501485) (.lf 25739746 26462474)) (.spT (.lf 23468326 23468326) (.lf 25714634 26424806))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_63 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12075328 12075328) (.lf 13197682 13530172)) (.spT (.lf 12051051 12051051) (.lf 13171981 13510896))) (.lf 18533830 18533830)) (.spT (.spC (.spT (.lf 12026907 12026907) (.lf 13159036 13491743)) (.spT (.lf 12002896 12002896) (.lf 13133410 13466117))) (.lf 18492351 18492351))) (.spC (.spT (.lf 23710356 23710356) (.lf 25926206 26655630)) (.spT (.lf 23674323 23674323) (.lf 25900875 26630299)))) (.spT (.spC (.spT (.spC (.spT (.lf 11979017 11979017) (.lf 13105885 13441970)) (.spT (.lf 11955268 11955268) (.lf 13086715 13416410))) (.lf 18451384 18451384)) (.spT (.spC (.spT (.lf 11931649 11931649) (.lf 13061171 13391030)) (.spT (.lf 11908158 11908158) (.lf 13042048 13365533))) (.lf 18410921 18410921))) (.spC (.spT (.lf 23638790 23638790) (.lf 25875587 26596967)) (.spT (.lf 23603747 23603747) (.lf 25837721 26559100))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11884794 11884794) (.lf 13016683 13346052)) (.spT (.lf 11861557 11861557) (.lf 12991260 13320629))) (.lf 18370953 18370953)) (.spT (.spC (.spT (.lf 11838445 11838445) (.lf 12978511 13301758)) (.spT (.lf 11815457 11815457) (.lf 12953162 13282747))) (.lf 18331473 18331473))) (.spC (.spT (.lf 23569188 23569188) (.lf 25812592 26523315)) (.spT (.lf 23535103 23535103) (.lf 25774855 26498157)))) (.spT (.spC (.spT (.spC (.spT (.lf 11792592 11792592) (.lf 12932751 13260501)) (.spT (.lf 11769850 11769850) (.lf 12907590 13235340))) (.lf 18292472 18292472)) (.spT (.spC (.spT (.lf 11747229 11747229) (.lf 12882429 13215332)) (.spT (.lf 11724729 11724729) (.lf 12863595 13190220))) (.lf 18253943 18253943))) (.spC (.spT (.lf 23501485 23501485) (.lf 25739746 26462474)) (.spT (.lf 23468326 23468326) (.lf 25714634 26424806)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211090094023504074286802403328, 0, true⟩) (by decide +kernel) c4_B0c_sub_63_p0 c4_B0c_sub_63_p1) c4_B0c_sub_63_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩) (by decide +kernel) c4_B0c_sub_63_p3 c4_B0c_sub_63_p4) c4_B0c_sub_63_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩) (by decide +kernel) c4_B0c_sub_63_p6 c4_B0c_sub_63_p7) c4_B0c_sub_63_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩) (by decide +kernel) c4_B0c_sub_63_p9 c4_B0c_sub_63_p10) c4_B0c_sub_63_p11)))

private theorem c4_B0c_sub_64_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11702348 11702348) (.lf 12840445 13164138)) (.spT (.lf 11680085 11680085) (.lf 12821673 13145366))) (.lf 18215878 18215878)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_64_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11657940 11657940) (.lf 12802900 13120528)) (.spT (.lf 11635911 11635911) (.lf 12784173 13101801))) (.lf 18178270 18178270)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_64_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23435619 23435619) (.lf 25691878 26401578)) (.spT (.lf 23403357 23403357) (.lf 25654280 26363980))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_64_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11613998 11613998) (.lf 12761290 13078353)) (.spT (.lf 11592200 11592200) (.lf 12742606 13059668))) (.lf 18141111 18141111)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_64_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11570515 11570515) (.lf 12717739 13034978)) (.spT (.lf 11548944 11548944) (.lf 12699100 13016340))) (.lf 18104395 18104395)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_64_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23371532 23371532) (.lf 25629252 26330975)) (.spT (.lf 23340138 23340138) (.lf 25604260 26305983))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_64_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11527485 11527485) (.lf 12678330 12996261)) (.spT (.lf 11506136 11506136) (.lf 12659750 12977680))) (.lf 18068113 18068113)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_64_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11484899 11484899) (.lf 12636247 12953084)) (.spT (.lf 11463770 11463770) (.lf 12617746 12928416))) (.lf 18032261 18032261)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_64_p8 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23309167 23309167) (.lf 25571653 26280172)) (.spT (.lf 23278613 23278613) (.lf 25546681 26242714))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_64_p9 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11442751 11442751) (.lf 12594168 12909127)) (.spT (.lf 11421839 11421839) (.lf 12575755 12890715))) (.lf 17996830 17996830)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_64_p10 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11401034 11401034) (.lf 12563435 12872432)) (.spT (.lf 11380336 11380336) (.lf 12538945 12847942))) (.lf 17743790 18183324)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_64_p11 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23248469 23248469) (.lf 25521708 26219813)) (.spT (.lf 23218729 23218729) (.lf 25496809 26194914))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_64 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11702348 11702348) (.lf 12840445 13164138)) (.spT (.lf 11680085 11680085) (.lf 12821673 13145366))) (.lf 18215878 18215878)) (.spT (.spC (.spT (.lf 11657940 11657940) (.lf 12802900 13120528)) (.spT (.lf 11635911 11635911) (.lf 12784173 13101801))) (.lf 18178270 18178270))) (.spC (.spT (.lf 23435619 23435619) (.lf 25691878 26401578)) (.spT (.lf 23403357 23403357) (.lf 25654280 26363980)))) (.spT (.spC (.spT (.spC (.spT (.lf 11613998 11613998) (.lf 12761290 13078353)) (.spT (.lf 11592200 11592200) (.lf 12742606 13059668))) (.lf 18141111 18141111)) (.spT (.spC (.spT (.lf 11570515 11570515) (.lf 12717739 13034978)) (.spT (.lf 11548944 11548944) (.lf 12699100 13016340))) (.lf 18104395 18104395))) (.spC (.spT (.lf 23371532 23371532) (.lf 25629252 26330975)) (.spT (.lf 23340138 23340138) (.lf 25604260 26305983))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11527485 11527485) (.lf 12678330 12996261)) (.spT (.lf 11506136 11506136) (.lf 12659750 12977680))) (.lf 18068113 18068113)) (.spT (.spC (.spT (.lf 11484899 11484899) (.lf 12636247 12953084)) (.spT (.lf 11463770 11463770) (.lf 12617746 12928416))) (.lf 18032261 18032261))) (.spC (.spT (.lf 23309167 23309167) (.lf 25571653 26280172)) (.spT (.lf 23278613 23278613) (.lf 25546681 26242714)))) (.spT (.spC (.spT (.spC (.spT (.lf 11442751 11442751) (.lf 12594168 12909127)) (.spT (.lf 11421839 11421839) (.lf 12575755 12890715))) (.lf 17996830 17996830)) (.spT (.spC (.spT (.lf 11401034 11401034) (.lf 12563435 12872432)) (.spT (.lf 11380336 11380336) (.lf 12538945 12847942))) (.lf 17743790 18183324))) (.spC (.spT (.lf 23248469 23248469) (.lf 25521708 26219813)) (.spT (.lf 23218729 23218729) (.lf 25496809 26194914)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩) (by decide +kernel) c4_B0c_sub_64_p0 c4_B0c_sub_64_p1) c4_B0c_sub_64_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩) (by decide +kernel) c4_B0c_sub_64_p3 c4_B0c_sub_64_p4) c4_B0c_sub_64_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩) (by decide +kernel) c4_B0c_sub_64_p6 c4_B0c_sub_64_p7) c4_B0c_sub_64_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩) (by decide +kernel) c4_B0c_sub_64_p9 c4_B0c_sub_64_p10) c4_B0c_sub_64_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12482909 12482909) (.lf 13588794 13942871)) (.spT (.lf 12456331 12456331) (.lf 13555634 13909711))) (.lf 18885187 18885187)) (.spT (.spC (.spT (.lf 12429905 12429905) (.lf 13535758 13890058)) (.spT (.lf 12403632 12403632) (.lf 13515921 13856996))) (.lf 18839281 18839281))) (.spC (.spT (.lf 24017656 24017656) (.lf 26206890 26951593)) (.spT (.lf 23977305 23977305) (.lf 26168557 26913260)))) (.spT (.spC (.spT (.spC (.spT (.lf 12377509 12377509) (.lf 13484553 13829351)) (.spT (.lf 12351536 12351536) (.lf 13458293 13809656))) (.lf 18793962 18793962)) (.spT (.spC (.spT (.lf 12325711 12325711) (.lf 13445086 13790106)) (.spT (.lf 12300032 12300032) (.lf 13412357 13757377))) (.lf 18749220 18749220))) (.spC (.spT (.lf 23937528 23937528) (.lf 26133145 26866907)) (.spT (.lf 23898313 23898313) (.lf 26107650 26841411))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12274499 12274499) (.lf 13390967 13736766)) (.spT (.lf 12249110 12249110) (.lf 13364864 13710662))) (.lf 18705045 18705045)) (.spT (.spC (.spT (.lf 12223865 12223865) (.lf 13338777 13683506)) (.spT (.lf 12198761 12198761) (.lf 13319247 13657466))) (.lf 18661428 18661428))) (.spC (.spT (.lf 23859652 23859652) (.lf 26072311 26805592)) (.spT (.lf 23821535 23821535) (.lf 26034138 26767418)))) (.spT (.spC (.spT (.spC (.spT (.lf 12173797 12173797) (.lf 13291402 13631663)) (.spT (.lf 12148974 12148974) (.lf 13265443 13612193))) (.lf 18618360 18618360)) (.spT (.spC (.spT (.lf 12124288 12124288) (.lf 13246068 13585324)) (.spT (.lf 12099740 12099740) (.lf 13226655 13565912))) (.lf 18575830 18575830))) (.spC (.spT (.lf 23783953 23783953) (.lf 25998804 26731446)) (.spT (.lf 23746896 23746896) (.lf 25973415 26706056)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12075328 12075328) (.lf 13197682 13530172)) (.spT (.lf 12051051 12051051) (.lf 13171981 13510896))) (.lf 18533830 18533830)) (.spT (.spC (.spT (.lf 12026907 12026907) (.lf 13159036 13491743)) (.spT (.lf 12002896 12002896) (.lf 13133410 13466117))) (.lf 18492351 18492351))) (.spC (.spT (.lf 23710356 23710356) (.lf 25926206 26655630)) (.spT (.lf 23674323 23674323) (.lf 25900875 26630299)))) (.spT (.spC (.spT (.spC (.spT (.lf 11979017 11979017) (.lf 13105885 13441970)) (.spT (.lf 11955268 11955268) (.lf 13086715 13416410))) (.lf 18451384 18451384)) (.spT (.spC (.spT (.lf 11931649 11931649) (.lf 13061171 13391030)) (.spT (.lf 11908158 11908158) (.lf 13042048 13365533))) (.lf 18410921 18410921))) (.spC (.spT (.lf 23638790 23638790) (.lf 25875587 26596967)) (.spT (.lf 23603747 23603747) (.lf 25837721 26559100))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11884794 11884794) (.lf 13016683 13346052)) (.spT (.lf 11861557 11861557) (.lf 12991260 13320629))) (.lf 18370953 18370953)) (.spT (.spC (.spT (.lf 11838445 11838445) (.lf 12978511 13301758)) (.spT (.lf 11815457 11815457) (.lf 12953162 13282747))) (.lf 18331473 18331473))) (.spC (.spT (.lf 23569188 23569188) (.lf 25812592 26523315)) (.spT (.lf 23535103 23535103) (.lf 25774855 26498157)))) (.spT (.spC (.spT (.spC (.spT (.lf 11792592 11792592) (.lf 12932751 13260501)) (.spT (.lf 11769850 11769850) (.lf 12907590 13235340))) (.lf 18292472 18292472)) (.spT (.spC (.spT (.lf 11747229 11747229) (.lf 12882429 13215332)) (.spT (.lf 11724729 11724729) (.lf 12863595 13190220))) (.lf 18253943 18253943))) (.spC (.spT (.lf 23501485 23501485) (.lf 25739746 26462474)) (.spT (.lf 23468326 23468326) (.lf 25714634 26424806)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11702348 11702348) (.lf 12840445 13164138)) (.spT (.lf 11680085 11680085) (.lf 12821673 13145366))) (.lf 18215878 18215878)) (.spT (.spC (.spT (.lf 11657940 11657940) (.lf 12802900 13120528)) (.spT (.lf 11635911 11635911) (.lf 12784173 13101801))) (.lf 18178270 18178270))) (.spC (.spT (.lf 23435619 23435619) (.lf 25691878 26401578)) (.spT (.lf 23403357 23403357) (.lf 25654280 26363980)))) (.spT (.spC (.spT (.spC (.spT (.lf 11613998 11613998) (.lf 12761290 13078353)) (.spT (.lf 11592200 11592200) (.lf 12742606 13059668))) (.lf 18141111 18141111)) (.spT (.spC (.spT (.lf 11570515 11570515) (.lf 12717739 13034978)) (.spT (.lf 11548944 11548944) (.lf 12699100 13016340))) (.lf 18104395 18104395))) (.spC (.spT (.lf 23371532 23371532) (.lf 25629252 26330975)) (.spT (.lf 23340138 23340138) (.lf 25604260 26305983))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11527485 11527485) (.lf 12678330 12996261)) (.spT (.lf 11506136 11506136) (.lf 12659750 12977680))) (.lf 18068113 18068113)) (.spT (.spC (.spT (.lf 11484899 11484899) (.lf 12636247 12953084)) (.spT (.lf 11463770 11463770) (.lf 12617746 12928416))) (.lf 18032261 18032261))) (.spC (.spT (.lf 23309167 23309167) (.lf 25571653 26280172)) (.spT (.lf 23278613 23278613) (.lf 25546681 26242714)))) (.spT (.spC (.spT (.spC (.spT (.lf 11442751 11442751) (.lf 12594168 12909127)) (.spT (.lf 11421839 11421839) (.lf 12575755 12890715))) (.lf 17996830 17996830)) (.spT (.spC (.spT (.lf 11401034 11401034) (.lf 12563435 12872432)) (.spT (.lf 11380336 11380336) (.lf 12538945 12847942))) (.lf 17743790 18183324))) (.spC (.spT (.lf 23248469 23248469) (.lf 25521708 26219813)) (.spT (.lf 23218729 23218729) (.lf 25496809 26194914)))))) = true) :=
  ⟨c4_B0c_sub_62, c4_B0c_sub_63, c4_B0c_sub_64⟩
