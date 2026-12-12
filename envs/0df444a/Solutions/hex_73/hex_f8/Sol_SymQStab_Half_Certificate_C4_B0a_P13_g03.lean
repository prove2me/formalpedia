-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P13_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:15:20.477259+00:00
-- url     : https://prove2.me/submissions/cc0b8111-0f4a-4068-a1c3-4a3c9a206102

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_212_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237454348297659907328794689536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15256263 15256263) (.lf 16570890 16611096)) (.spT (.lf 15250032 15250032) (.lf 16562803 16603008))) (.lf 21922696 21922696)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_212_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237454348297659907328794689536, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15243832 15243832) (.lf 16554708 16593629)) (.spT (.lf 15237662 15237662) (.lf 16546628 16585550))) (.lf 21904873 21904873)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_212_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27258337 27258337) (.lf 29875066 29966114)) (.spT (.lf 27236176 27236176) (.lf 29860479 29951527))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_212_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237609090802570579863157080064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15231522 15231522) (.lf 16538572 16578808)) (.spT (.lf 15225412 15225412) (.lf 16538572 16578808))) (.lf 21887224 21887224)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_212_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237609090802570579863157080064, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15219333 15219333) (.lf 16530497 16573340)) (.spT (.lf 15213283 15213283) (.lf 16522429 16565273))) (.lf 21869747 21869747)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_212_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27214232 27214232) (.lf 29831361 29915573)) (.spT (.lf 27192502 27192502) (.lf 29802243 29886455))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_212_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237763833307481252397519470592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15207263 15207263) (.lf 16514381 16556280)) (.spT (.lf 15201273 15201273) (.lf 16506322 16548220))) (.lf 21852443 21852443)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_212_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237763833307481252397519470592, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15195312 15195312) (.lf 16506318 16545626)) (.spT (.lf 15189381 15189381) (.lf 16498262 16537570))) (.lf 21835309 21835309)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_212_p8 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27170986 27170986) (.lf 29787726 29871940)) (.spT (.lf 27149682 27149682) (.lf 29758651 29842865))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_212_p9 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237918575812391924931881861120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15183480 15183480) (.lf 16490214 16530563)) (.spT (.lf 15177608 15177608) (.lf 16482166 16522515))) (.lf 21818346 21818346)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_212_p10 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237918575812391924931881861120, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15171766 15171766) (.lf 16482162 16519925)) (.spT (.lf 15165953 15165953) (.lf 16474118 16511881))) (.lf 21801552 21801552)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_212_p11 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27128590 27128590) (.lf 29744135 29820562)) (.spT (.lf 27107709 27107709) (.lf 29729618 29806046))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_212 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15256263 15256263) (.lf 16570890 16611096)) (.spT (.lf 15250032 15250032) (.lf 16562803 16603008))) (.lf 21922696 21922696)) (.spT (.spC (.spT (.lf 15243832 15243832) (.lf 16554708 16593629)) (.spT (.lf 15237662 15237662) (.lf 16546628 16585550))) (.lf 21904873 21904873))) (.spC (.spT (.lf 27258337 27258337) (.lf 29875066 29966114)) (.spT (.lf 27236176 27236176) (.lf 29860479 29951527)))) (.spT (.spC (.spT (.spC (.spT (.lf 15231522 15231522) (.lf 16538572 16578808)) (.spT (.lf 15225412 15225412) (.lf 16538572 16578808))) (.lf 21887224 21887224)) (.spT (.spC (.spT (.lf 15219333 15219333) (.lf 16530497 16573340)) (.spT (.lf 15213283 15213283) (.lf 16522429 16565273))) (.lf 21869747 21869747))) (.spC (.spT (.lf 27214232 27214232) (.lf 29831361 29915573)) (.spT (.lf 27192502 27192502) (.lf 29802243 29886455))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15207263 15207263) (.lf 16514381 16556280)) (.spT (.lf 15201273 15201273) (.lf 16506322 16548220))) (.lf 21852443 21852443)) (.spT (.spC (.spT (.lf 15195312 15195312) (.lf 16506318 16545626)) (.spT (.lf 15189381 15189381) (.lf 16498262 16537570))) (.lf 21835309 21835309))) (.spC (.spT (.lf 27170986 27170986) (.lf 29787726 29871940)) (.spT (.lf 27149682 27149682) (.lf 29758651 29842865)))) (.spT (.spC (.spT (.spC (.spT (.lf 15183480 15183480) (.lf 16490214 16530563)) (.spT (.lf 15177608 15177608) (.lf 16482166 16522515))) (.lf 21818346 21818346)) (.spT (.spC (.spT (.lf 15171766 15171766) (.lf 16482162 16519925)) (.spT (.lf 15165953 15165953) (.lf 16474118 16511881))) (.lf 21801552 21801552))) (.spC (.spT (.lf 27128590 27128590) (.lf 29744135 29820562)) (.spT (.lf 27107709 27107709) (.lf 29729618 29806046)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237454348297659907328794689536, 0, true⟩) (by decide +kernel) c4_B0a_sub_212_p0 c4_B0a_sub_212_p1) c4_B0a_sub_212_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237609090802570579863157080064, 0, true⟩) (by decide +kernel) c4_B0a_sub_212_p3 c4_B0a_sub_212_p4) c4_B0a_sub_212_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237763833307481252397519470592, 0, true⟩) (by decide +kernel) c4_B0a_sub_212_p6 c4_B0a_sub_212_p7) c4_B0a_sub_212_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237918575812391924931881861120, 0, true⟩) (by decide +kernel) c4_B0a_sub_212_p9 c4_B0a_sub_212_p10) c4_B0a_sub_212_p11)))

private theorem c4_B0a_sub_213_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238073318317302597466244251648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15160169 15160169) (.lf 16466031 16506440)) (.spT (.lf 15154415 15154415) (.lf 16457995 16498404))) (.lf 21784926 21784926)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_213_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238073318317302597466244251648, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15148689 15148689) (.lf 16449959 16489074)) (.spT (.lf 15142993 15142993) (.lf 16449959 16489074))) (.lf 21768468 21768468)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_213_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27087037 27087037) (.lf 29686019 29772785)) (.spT (.lf 27066573 27066573) (.lf 29671524 29758290))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_213_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238228060822213270000606642176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15137325 15137325) (.lf 16441934 16482369)) (.spT (.lf 15131687 15131687) (.lf 16433910 16474344))) (.lf 21752178 21752178)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_213_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238228060822213270000606642176, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15126077 15126077) (.lf 16425885 16465028)) (.spT (.lf 15120497 15120497) (.lf 16425885 16457008))) (.lf 21736053 21736053)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_213_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27046318 27046318) (.lf 29657050 29729299)) (.spT (.lf 27026268 27026268) (.lf 29628102 29714825))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_213_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238382803327123942534969032704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15114945 15114945) (.lf 16417838 16450285)) (.spT (.lf 15109421 15109421) (.lf 16409825 16450285))) (.lf 21720093 21720093)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_213_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238382803327123942534969032704, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15103926 15103926) (.lf 16409809 16442272)) (.spT (.lf 15098460 15098460) (.lf 16401805 16434268))) (.lf 21704298 21704298)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_213_p8 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27006424 27006424) (.lf 29613586 29685814)) (.spT (.lf 26986785 26986785) (.lf 29584681 29656909))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_213_p9 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238537545832034615069331423232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15093022 15093022) (.lf 16393811 16426296)) (.spT (.lf 15087612 15087612) (.lf 16385811 16426296))) (.lf 21688667 21688667)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_213_p10 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238537545832034615069331423232, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15082231 15082231) (.lf 16385807 16417007)) (.spT (.lf 15076878 15076878) (.lf 16377810 16409010))) (.lf 21673198 21673198)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_213_p11 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26967349 26967349) (.lf 29570249 29642456)) (.spT (.lf 26948116 26948116) (.lf 29541386 29613593))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_213 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15160169 15160169) (.lf 16466031 16506440)) (.spT (.lf 15154415 15154415) (.lf 16457995 16498404))) (.lf 21784926 21784926)) (.spT (.spC (.spT (.lf 15148689 15148689) (.lf 16449959 16489074)) (.spT (.lf 15142993 15142993) (.lf 16449959 16489074))) (.lf 21768468 21768468))) (.spC (.spT (.lf 27087037 27087037) (.lf 29686019 29772785)) (.spT (.lf 27066573 27066573) (.lf 29671524 29758290)))) (.spT (.spC (.spT (.spC (.spT (.lf 15137325 15137325) (.lf 16441934 16482369)) (.spT (.lf 15131687 15131687) (.lf 16433910 16474344))) (.lf 21752178 21752178)) (.spT (.spC (.spT (.lf 15126077 15126077) (.lf 16425885 16465028)) (.spT (.lf 15120497 15120497) (.lf 16425885 16457008))) (.lf 21736053 21736053))) (.spC (.spT (.lf 27046318 27046318) (.lf 29657050 29729299)) (.spT (.lf 27026268 27026268) (.lf 29628102 29714825))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15114945 15114945) (.lf 16417838 16450285)) (.spT (.lf 15109421 15109421) (.lf 16409825 16450285))) (.lf 21720093 21720093)) (.spT (.spC (.spT (.lf 15103926 15103926) (.lf 16409809 16442272)) (.spT (.lf 15098460 15098460) (.lf 16401805 16434268))) (.lf 21704298 21704298))) (.spC (.spT (.lf 27006424 27006424) (.lf 29613586 29685814)) (.spT (.lf 26986785 26986785) (.lf 29584681 29656909)))) (.spT (.spC (.spT (.spC (.spT (.lf 15093022 15093022) (.lf 16393811 16426296)) (.spT (.lf 15087612 15087612) (.lf 16385811 16426296))) (.lf 21688667 21688667)) (.spT (.spC (.spT (.lf 15082231 15082231) (.lf 16385807 16417007)) (.spT (.lf 15076878 15076878) (.lf 16377810 16409010))) (.lf 21673198 21673198))) (.spC (.spT (.lf 26967349 26967349) (.lf 29570249 29642456)) (.spT (.lf 26948116 26948116) (.lf 29541386 29613593)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238073318317302597466244251648, 0, true⟩) (by decide +kernel) c4_B0a_sub_213_p0 c4_B0a_sub_213_p1) c4_B0a_sub_213_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238228060822213270000606642176, 0, true⟩) (by decide +kernel) c4_B0a_sub_213_p3 c4_B0a_sub_213_p4) c4_B0a_sub_213_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238382803327123942534969032704, 0, true⟩) (by decide +kernel) c4_B0a_sub_213_p6 c4_B0a_sub_213_p7) c4_B0a_sub_213_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238537545832034615069331423232, 0, true⟩) (by decide +kernel) c4_B0a_sub_213_p9 c4_B0a_sub_213_p10) c4_B0a_sub_213_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15256263 15256263) (.lf 16570890 16611096)) (.spT (.lf 15250032 15250032) (.lf 16562803 16603008))) (.lf 21922696 21922696)) (.spT (.spC (.spT (.lf 15243832 15243832) (.lf 16554708 16593629)) (.spT (.lf 15237662 15237662) (.lf 16546628 16585550))) (.lf 21904873 21904873))) (.spC (.spT (.lf 27258337 27258337) (.lf 29875066 29966114)) (.spT (.lf 27236176 27236176) (.lf 29860479 29951527)))) (.spT (.spC (.spT (.spC (.spT (.lf 15231522 15231522) (.lf 16538572 16578808)) (.spT (.lf 15225412 15225412) (.lf 16538572 16578808))) (.lf 21887224 21887224)) (.spT (.spC (.spT (.lf 15219333 15219333) (.lf 16530497 16573340)) (.spT (.lf 15213283 15213283) (.lf 16522429 16565273))) (.lf 21869747 21869747))) (.spC (.spT (.lf 27214232 27214232) (.lf 29831361 29915573)) (.spT (.lf 27192502 27192502) (.lf 29802243 29886455))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15207263 15207263) (.lf 16514381 16556280)) (.spT (.lf 15201273 15201273) (.lf 16506322 16548220))) (.lf 21852443 21852443)) (.spT (.spC (.spT (.lf 15195312 15195312) (.lf 16506318 16545626)) (.spT (.lf 15189381 15189381) (.lf 16498262 16537570))) (.lf 21835309 21835309))) (.spC (.spT (.lf 27170986 27170986) (.lf 29787726 29871940)) (.spT (.lf 27149682 27149682) (.lf 29758651 29842865)))) (.spT (.spC (.spT (.spC (.spT (.lf 15183480 15183480) (.lf 16490214 16530563)) (.spT (.lf 15177608 15177608) (.lf 16482166 16522515))) (.lf 21818346 21818346)) (.spT (.spC (.spT (.lf 15171766 15171766) (.lf 16482162 16519925)) (.spT (.lf 15165953 15165953) (.lf 16474118 16511881))) (.lf 21801552 21801552))) (.spC (.spT (.lf 27128590 27128590) (.lf 29744135 29820562)) (.spT (.lf 27107709 27107709) (.lf 29729618 29806046)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15160169 15160169) (.lf 16466031 16506440)) (.spT (.lf 15154415 15154415) (.lf 16457995 16498404))) (.lf 21784926 21784926)) (.spT (.spC (.spT (.lf 15148689 15148689) (.lf 16449959 16489074)) (.spT (.lf 15142993 15142993) (.lf 16449959 16489074))) (.lf 21768468 21768468))) (.spC (.spT (.lf 27087037 27087037) (.lf 29686019 29772785)) (.spT (.lf 27066573 27066573) (.lf 29671524 29758290)))) (.spT (.spC (.spT (.spC (.spT (.lf 15137325 15137325) (.lf 16441934 16482369)) (.spT (.lf 15131687 15131687) (.lf 16433910 16474344))) (.lf 21752178 21752178)) (.spT (.spC (.spT (.lf 15126077 15126077) (.lf 16425885 16465028)) (.spT (.lf 15120497 15120497) (.lf 16425885 16457008))) (.lf 21736053 21736053))) (.spC (.spT (.lf 27046318 27046318) (.lf 29657050 29729299)) (.spT (.lf 27026268 27026268) (.lf 29628102 29714825))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15114945 15114945) (.lf 16417838 16450285)) (.spT (.lf 15109421 15109421) (.lf 16409825 16450285))) (.lf 21720093 21720093)) (.spT (.spC (.spT (.lf 15103926 15103926) (.lf 16409809 16442272)) (.spT (.lf 15098460 15098460) (.lf 16401805 16434268))) (.lf 21704298 21704298))) (.spC (.spT (.lf 27006424 27006424) (.lf 29613586 29685814)) (.spT (.lf 26986785 26986785) (.lf 29584681 29656909)))) (.spT (.spC (.spT (.spC (.spT (.lf 15093022 15093022) (.lf 16393811 16426296)) (.spT (.lf 15087612 15087612) (.lf 16385811 16426296))) (.lf 21688667 21688667)) (.spT (.spC (.spT (.lf 15082231 15082231) (.lf 16385807 16417007)) (.spT (.lf 15076878 15076878) (.lf 16377810 16409010))) (.lf 21673198 21673198))) (.spC (.spT (.lf 26967349 26967349) (.lf 29570249 29642456)) (.spT (.lf 26948116 26948116) (.lf 29541386 29613593)))))) = true) :=
  ⟨c4_B0a_sub_212, c4_B0a_sub_213⟩
