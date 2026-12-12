-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:31:41.449784+00:00
-- url     : https://prove2.me/submissions/fec110bf-fb7b-4fe4-99b5-eaef4a2b6702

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

private theorem c4_B0b_sub_24_p0 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208754449340008610721270071296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9481569 9481569) (.lf 10493885 10655706)) (.spT (.lf 9465166 9465166) (.lf 10473429 10640364))) (.lf 14939971 14939971)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_24_p1 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208754449340008610721270071296, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9448835 9448835) (.lf 10463161 10624002)) (.spT (.lf 9432576 9432576) (.lf 10442745 10608690))) (.lf 14909996 14909996)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_24_p2 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19313260 19313260) (.lf 21307116 21702845)) (.spT (.lf 19285435 19285435) (.lf 21275951 21671679))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_24_p3 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208764120746565527754667720704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9416389 9416389) (.lf 10428741 10593520)) (.spT (.lf 9400272 9400272) (.lf 10413472 10578251))) (.lf 14880304 14880304)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_24_p4 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208764120746565527754667720704, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9384227 9384227) (.lf 10398272 10563127)) (.spT (.lf 9368251 9368251) (.lf 10383033 10542808))) (.lf 14850891 14850891)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_24_p5 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19257890 19257890) (.lf 21248655 21640199)) (.spT (.lf 19230620 19230620) (.lf 21227884 21619428))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_24_p6 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208773792153122444788065370112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9352345 9352345) (.lf 10367851 10528017)) (.spT (.lf 9336508 9336508) (.lf 10347581 10512815))) (.lf 14821754 14821754)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_24_p7 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208773792153122444788065370112, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9320740 9320740) (.lf 10337535 10497830)) (.spT (.lf 9305040 9305040) (.lf 10317325 10482673))) (.lf 14792888 14792888)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_24_p8 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19203623 19203623) (.lf 21196884 21588073)) (.spT (.lf 19176894 19176894) (.lf 21176184 21567373))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_24_p9 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208783463559679361821463019520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9289409 9289409) (.lf 10308854 10472366)) (.spT (.lf 9273844 9273844) (.lf 10288778 10452291))) (.lf 14764291 14764291)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_24_p10 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208783463559679361821463019520, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9258347 9258347) (.lf 10278701 10436200)) (.spT (.lf 9242916 9242916) (.lf 10258665 10421172))) (.lf 14735958 14735958)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_24_p11 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19150429 19150429) (.lf 21155514 21541921)) (.spT (.lf 19124226 19124226) (.lf 21124555 21510961))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_24 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9481569 9481569) (.lf 10493885 10655706)) (.spT (.lf 9465166 9465166) (.lf 10473429 10640364))) (.lf 14939971 14939971)) (.spT (.spC (.spT (.lf 9448835 9448835) (.lf 10463161 10624002)) (.spT (.lf 9432576 9432576) (.lf 10442745 10608690))) (.lf 14909996 14909996))) (.spC (.spT (.lf 19313260 19313260) (.lf 21307116 21702845)) (.spT (.lf 19285435 19285435) (.lf 21275951 21671679)))) (.spT (.spC (.spT (.spC (.spT (.lf 9416389 9416389) (.lf 10428741 10593520)) (.spT (.lf 9400272 9400272) (.lf 10413472 10578251))) (.lf 14880304 14880304)) (.spT (.spC (.spT (.lf 9384227 9384227) (.lf 10398272 10563127)) (.spT (.lf 9368251 9368251) (.lf 10383033 10542808))) (.lf 14850891 14850891))) (.spC (.spT (.lf 19257890 19257890) (.lf 21248655 21640199)) (.spT (.lf 19230620 19230620) (.lf 21227884 21619428))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9352345 9352345) (.lf 10367851 10528017)) (.spT (.lf 9336508 9336508) (.lf 10347581 10512815))) (.lf 14821754 14821754)) (.spT (.spC (.spT (.lf 9320740 9320740) (.lf 10337535 10497830)) (.spT (.lf 9305040 9305040) (.lf 10317325 10482673))) (.lf 14792888 14792888))) (.spC (.spT (.lf 19203623 19203623) (.lf 21196884 21588073)) (.spT (.lf 19176894 19176894) (.lf 21176184 21567373)))) (.spT (.spC (.spT (.spC (.spT (.lf 9289409 9289409) (.lf 10308854 10472366)) (.spT (.lf 9273844 9273844) (.lf 10288778 10452291))) (.lf 14764291 14764291)) (.spT (.spC (.spT (.lf 9258347 9258347) (.lf 10278701 10436200)) (.spT (.lf 9242916 9242916) (.lf 10258665 10421172))) (.lf 14735958 14735958))) (.spC (.spT (.lf 19150429 19150429) (.lf 21155514 21541921)) (.spT (.lf 19124226 19124226) (.lf 21124555 21510961)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208754449340008610721270071296, 0, true⟩) (by decide +kernel) c4_B0b_sub_24_p0 c4_B0b_sub_24_p1) c4_B0b_sub_24_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208764120746565527754667720704, 0, true⟩) (by decide +kernel) c4_B0b_sub_24_p3 c4_B0b_sub_24_p4) c4_B0b_sub_24_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208773792153122444788065370112, 0, true⟩) (by decide +kernel) c4_B0b_sub_24_p6 c4_B0b_sub_24_p7) c4_B0b_sub_24_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208783463559679361821463019520, 0, true⟩) (by decide +kernel) c4_B0b_sub_24_p9 c4_B0b_sub_24_p10) c4_B0b_sub_24_p11)))

private theorem c4_B0b_sub_25_p0 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208793134966236278854860668928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9227551 9227551) (.lf 10244605 10403797)) (.spT (.lf 9212251 9212251) (.lf 10229621 10388812))) (.lf 14707886 14707886)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_25_p1 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208793134966236278854860668928, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9197017 9197017) (.lf 10214709 10378989)) (.spT (.lf 9181848 9181848) (.lf 10199760 10359058))) (.lf 14680073 14680073)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_25_p2 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19098281 19098281) (.lf 21104028 21490200)) (.spT (.lf 19072591 19072591) (.lf 21083459 21459346))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_25_p3 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208802806372793195888258318336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9166744 9166744) (.lf 10184822 10344469)) (.spT (.lf 9151703 9151703) (.lf 10169910 10329557))) (.lf 14652513 14652513)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_25_p4 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208802806372793195888258318336, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9136726 9136726) (.lf 10155046 10313720)) (.spT (.lf 9121812 9121812) (.lf 10140164 10298838))) (.lf 14625205 14625205)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_25_p5 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19047151 19047151) (.lf 21045920 21438488)) (.spT (.lf 19021960 19021960) (.lf 21025348 21407629))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_25_p6 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208812477779350112921655967744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9106961 9106961) (.lf 10130333 10285490)) (.spT (.lf 9092172 9092172) (.lf 10110528 10265685))) (.lf 14598145 14598145)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_25_p7 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208812477779350112921655967744, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9077445 9077445) (.lf 10095759 10255948)) (.spT (.lf 9062780 9062780) (.lf 10085880 10241130))) (.lf 14571329 14571329)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_25_p8 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18997013 18997013) (.lf 21004995 21384799)) (.spT (.lf 18972308 18972308) (.lf 20984492 21364296))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_25_p9 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208822149185907029955053617152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9048176 9048176) (.lf 10071842 10227368)) (.spT (.lf 9033633 9033633) (.lf 10057096 10212621))) (.lf 14544755 14544755)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_25_p10 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208822149185907029955053617152, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9019151 9019151) (.lf 10042986 10196872)) (.spT (.lf 9004728 9004728) (.lf 10028296 10182182))) (.lf 14518419 14518419)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_25_p11 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18947841 18947841) (.lf 20953738 21338877)) (.spT (.lf 18923609 18923609) (.lf 20933296 21318435))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_25 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9227551 9227551) (.lf 10244605 10403797)) (.spT (.lf 9212251 9212251) (.lf 10229621 10388812))) (.lf 14707886 14707886)) (.spT (.spC (.spT (.lf 9197017 9197017) (.lf 10214709 10378989)) (.spT (.lf 9181848 9181848) (.lf 10199760 10359058))) (.lf 14680073 14680073))) (.spC (.spT (.lf 19098281 19098281) (.lf 21104028 21490200)) (.spT (.lf 19072591 19072591) (.lf 21083459 21459346)))) (.spT (.spC (.spT (.spC (.spT (.lf 9166744 9166744) (.lf 10184822 10344469)) (.spT (.lf 9151703 9151703) (.lf 10169910 10329557))) (.lf 14652513 14652513)) (.spT (.spC (.spT (.lf 9136726 9136726) (.lf 10155046 10313720)) (.spT (.lf 9121812 9121812) (.lf 10140164 10298838))) (.lf 14625205 14625205))) (.spC (.spT (.lf 19047151 19047151) (.lf 21045920 21438488)) (.spT (.lf 19021960 19021960) (.lf 21025348 21407629))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9106961 9106961) (.lf 10130333 10285490)) (.spT (.lf 9092172 9092172) (.lf 10110528 10265685))) (.lf 14598145 14598145)) (.spT (.spC (.spT (.lf 9077445 9077445) (.lf 10095759 10255948)) (.spT (.lf 9062780 9062780) (.lf 10085880 10241130))) (.lf 14571329 14571329))) (.spC (.spT (.lf 18997013 18997013) (.lf 21004995 21384799)) (.spT (.lf 18972308 18972308) (.lf 20984492 21364296)))) (.spT (.spC (.spT (.spC (.spT (.lf 9048176 9048176) (.lf 10071842 10227368)) (.spT (.lf 9033633 9033633) (.lf 10057096 10212621))) (.lf 14544755 14544755)) (.spT (.spC (.spT (.lf 9019151 9019151) (.lf 10042986 10196872)) (.spT (.lf 9004728 9004728) (.lf 10028296 10182182))) (.lf 14518419 14518419))) (.spC (.spT (.lf 18947841 18947841) (.lf 20953738 21338877)) (.spT (.lf 18923609 18923609) (.lf 20933296 21318435)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208793134966236278854860668928, 0, true⟩) (by decide +kernel) c4_B0b_sub_25_p0 c4_B0b_sub_25_p1) c4_B0b_sub_25_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208802806372793195888258318336, 0, true⟩) (by decide +kernel) c4_B0b_sub_25_p3 c4_B0b_sub_25_p4) c4_B0b_sub_25_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208812477779350112921655967744, 0, true⟩) (by decide +kernel) c4_B0b_sub_25_p6 c4_B0b_sub_25_p7) c4_B0b_sub_25_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208822149185907029955053617152, 0, true⟩) (by decide +kernel) c4_B0b_sub_25_p9 c4_B0b_sub_25_p10) c4_B0b_sub_25_p11)))

private theorem c4_B0b_sub_26_p0 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208831820592463946988451266560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8990365 8990365) (.lf 10014155 10168912)) (.spT (.lf 8976062 8976062) (.lf 10004395 10154272))) (.lf 14492319 14492319)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_26_p1 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208831820592463946988451266560, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8961817 8961817) (.lf 9984912 10145227)) (.spT (.lf 8947632 8947632) (.lf 9970300 10125745))) (.lf 14466452 14466452)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_26_p2 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18899610 18899610) (.lf 20916063 21297771)) (.spT (.lf 18875840 18875840) (.lf 20885394 21267102))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_26_p3 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208841491999020864021848915968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8933504 8933504) (.lf 9960540 10114171)) (.spT (.lf 8919434 8919434) (.lf 9945956 10099587))) (.lf 14440814 14440814)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_26_p4 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208841491999020864021848915968, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8905422 8905422) (.lf 9931420 10084072)) (.spT (.lf 8891466 8891466) (.lf 9916865 10069516))) (.lf 14415403 14415403)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_26_p5 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18852296 18852296) (.lf 20875231 21251863)) (.spT (.lf 18828976 18828976) (.lf 20854845 21221284))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_26_p6 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8877568 8877568) (.lf 9907187 10060170)) (.spT (.lf 8863726 8863726) (.lf 9887818 10040801))) (.lf 14390216 14390216)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_26_p7 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8849940 8849940) (.lf 9878778 10031811)) (.spT (.lf 8836210 8836210) (.lf 9864314 10017347))) (.lf 14365250 14365250)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_26_p8 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18805877 18805877) (.lf 20834474 21200655)) (.spT (.lf 18782996 18782996) (.lf 20803984 21180328))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_26_p9 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8822536 8822536) (.lf 9850186 10002544)) (.spT (.lf 8808916 8808916) (.lf 9835764 9988122))) (.lf 14340503 14340503)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_26_p10 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8795351 8795351) (.lf 9826705 9977569)) (.spT (.lf 8781841 8781841) (.lf 9817127 9963203))) (.lf 14315971 14315971)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_26_p11 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18760330 18760330) (.lf 20783683 21161908)) (.spT (.lf 18737877 18737877) (.lf 20763406 21141631))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_26 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8990365 8990365) (.lf 10014155 10168912)) (.spT (.lf 8976062 8976062) (.lf 10004395 10154272))) (.lf 14492319 14492319)) (.spT (.spC (.spT (.lf 8961817 8961817) (.lf 9984912 10145227)) (.spT (.lf 8947632 8947632) (.lf 9970300 10125745))) (.lf 14466452 14466452))) (.spC (.spT (.lf 18899610 18899610) (.lf 20916063 21297771)) (.spT (.lf 18875840 18875840) (.lf 20885394 21267102)))) (.spT (.spC (.spT (.spC (.spT (.lf 8933504 8933504) (.lf 9960540 10114171)) (.spT (.lf 8919434 8919434) (.lf 9945956 10099587))) (.lf 14440814 14440814)) (.spT (.spC (.spT (.lf 8905422 8905422) (.lf 9931420 10084072)) (.spT (.lf 8891466 8891466) (.lf 9916865 10069516))) (.lf 14415403 14415403))) (.spC (.spT (.lf 18852296 18852296) (.lf 20875231 21251863)) (.spT (.lf 18828976 18828976) (.lf 20854845 21221284))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8877568 8877568) (.lf 9907187 10060170)) (.spT (.lf 8863726 8863726) (.lf 9887818 10040801))) (.lf 14390216 14390216)) (.spT (.spC (.spT (.lf 8849940 8849940) (.lf 9878778 10031811)) (.spT (.lf 8836210 8836210) (.lf 9864314 10017347))) (.lf 14365250 14365250))) (.spC (.spT (.lf 18805877 18805877) (.lf 20834474 21200655)) (.spT (.lf 18782996 18782996) (.lf 20803984 21180328)))) (.spT (.spC (.spT (.spC (.spT (.lf 8822536 8822536) (.lf 9850186 10002544)) (.spT (.lf 8808916 8808916) (.lf 9835764 9988122))) (.lf 14340503 14340503)) (.spT (.spC (.spT (.lf 8795351 8795351) (.lf 9826705 9977569)) (.spT (.lf 8781841 8781841) (.lf 9817127 9963203))) (.lf 14315971 14315971))) (.spC (.spT (.lf 18760330 18760330) (.lf 20783683 21161908)) (.spT (.lf 18737877 18737877) (.lf 20763406 21141631)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208831820592463946988451266560, 0, true⟩) (by decide +kernel) c4_B0b_sub_26_p0 c4_B0b_sub_26_p1) c4_B0b_sub_26_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208841491999020864021848915968, 0, true⟩) (by decide +kernel) c4_B0b_sub_26_p3 c4_B0b_sub_26_p4) c4_B0b_sub_26_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩) (by decide +kernel) c4_B0b_sub_26_p6 c4_B0b_sub_26_p7) c4_B0b_sub_26_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩) (by decide +kernel) c4_B0b_sub_26_p9 c4_B0b_sub_26_p10) c4_B0b_sub_26_p11)))

private theorem c4_B0b_sub_27_p0 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8768385 8768385) (.lf 9798130 9947190)) (.spT (.lf 8754982 8754982) (.lf 9788575 9937635))) (.lf 14291653 14291653)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_27_p1 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8741633 8741633) (.lf 9769524 9923452)) (.spT (.lf 8728338 8728338) (.lf 9759993 9909155))) (.lf 14267545 14267545)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_27_p2 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18715633 18715633) (.lf 20733379 21119194)) (.spT (.lf 18693597 18693597) (.lf 20723275 21098986))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_27_p3 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8715095 8715095) (.lf 9745687 9896205)) (.spT (.lf 8701904 8701904) (.lf 9736170 9881929))) (.lf 14243645 14243645)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_27_p4 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8688766 8688766) (.lf 9719798 9870384)) (.spT (.lf 8675679 8675679) (.lf 9710311 9856153))) (.lf 14219950 14219950)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_27_p5 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18671766 18671766) (.lf 20702968 21068363)) (.spT (.lf 18650138 18650138) (.lf 20682810 21048204))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_27_p6 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8662644 8662644) (.lf 9693907 9845889)) (.spT (.lf 8649660 8649660) (.lf 9684449 9831702))) (.lf 14196459 14196459)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_27_p7 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8636728 8636728) (.lf 9670272 9817589)) (.spT (.lf 8623846 8623846) (.lf 9660833 9808150))) (.lf 14173168 14173168)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_27_p8 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18628709 18628709) (.lf 20662434 21027546)) (.spT (.lf 18607477 18607477) (.lf 20642335 21007447))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_27_p9 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8611014 8611014) (.lf 9646686 9795029)) (.spT (.lf 8598232 8598232) (.lf 9632562 9780905))) (.lf 14150075 14150075)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_27_p10 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8585500 8585500) (.lf 9623128 9770464)) (.spT (.lf 8572818 8572818) (.lf 9609031 9756368))) (.lf 14127178 14127178)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_27_p11 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18586441 18586441) (.lf 20618227 20995121)) (.spT (.lf 18565597 18565597) (.lf 20598052 20974946))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_27 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8768385 8768385) (.lf 9798130 9947190)) (.spT (.lf 8754982 8754982) (.lf 9788575 9937635))) (.lf 14291653 14291653)) (.spT (.spC (.spT (.lf 8741633 8741633) (.lf 9769524 9923452)) (.spT (.lf 8728338 8728338) (.lf 9759993 9909155))) (.lf 14267545 14267545))) (.spC (.spT (.lf 18715633 18715633) (.lf 20733379 21119194)) (.spT (.lf 18693597 18693597) (.lf 20723275 21098986)))) (.spT (.spC (.spT (.spC (.spT (.lf 8715095 8715095) (.lf 9745687 9896205)) (.spT (.lf 8701904 8701904) (.lf 9736170 9881929))) (.lf 14243645 14243645)) (.spT (.spC (.spT (.lf 8688766 8688766) (.lf 9719798 9870384)) (.spT (.lf 8675679 8675679) (.lf 9710311 9856153))) (.lf 14219950 14219950))) (.spC (.spT (.lf 18671766 18671766) (.lf 20702968 21068363)) (.spT (.lf 18650138 18650138) (.lf 20682810 21048204))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8662644 8662644) (.lf 9693907 9845889)) (.spT (.lf 8649660 8649660) (.lf 9684449 9831702))) (.lf 14196459 14196459)) (.spT (.spC (.spT (.lf 8636728 8636728) (.lf 9670272 9817589)) (.spT (.lf 8623846 8623846) (.lf 9660833 9808150))) (.lf 14173168 14173168))) (.spC (.spT (.lf 18628709 18628709) (.lf 20662434 21027546)) (.spT (.lf 18607477 18607477) (.lf 20642335 21007447)))) (.spT (.spC (.spT (.spC (.spT (.lf 8611014 8611014) (.lf 9646686 9795029)) (.spT (.lf 8598232 8598232) (.lf 9632562 9780905))) (.lf 14150075 14150075)) (.spT (.spC (.spT (.lf 8585500 8585500) (.lf 9623128 9770464)) (.spT (.lf 8572818 8572818) (.lf 9609031 9756368))) (.lf 14127178 14127178))) (.spC (.spT (.lf 18586441 18586441) (.lf 20618227 20995121)) (.spT (.lf 18565597 18565597) (.lf 20598052 20974946)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩) (by decide +kernel) c4_B0b_sub_27_p0 c4_B0b_sub_27_p1) c4_B0b_sub_27_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩) (by decide +kernel) c4_B0b_sub_27_p3 c4_B0b_sub_27_p4) c4_B0b_sub_27_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩) (by decide +kernel) c4_B0b_sub_27_p6 c4_B0b_sub_27_p7) c4_B0b_sub_27_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩) (by decide +kernel) c4_B0b_sub_27_p9 c4_B0b_sub_27_p10) c4_B0b_sub_27_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9481569 9481569) (.lf 10493885 10655706)) (.spT (.lf 9465166 9465166) (.lf 10473429 10640364))) (.lf 14939971 14939971)) (.spT (.spC (.spT (.lf 9448835 9448835) (.lf 10463161 10624002)) (.spT (.lf 9432576 9432576) (.lf 10442745 10608690))) (.lf 14909996 14909996))) (.spC (.spT (.lf 19313260 19313260) (.lf 21307116 21702845)) (.spT (.lf 19285435 19285435) (.lf 21275951 21671679)))) (.spT (.spC (.spT (.spC (.spT (.lf 9416389 9416389) (.lf 10428741 10593520)) (.spT (.lf 9400272 9400272) (.lf 10413472 10578251))) (.lf 14880304 14880304)) (.spT (.spC (.spT (.lf 9384227 9384227) (.lf 10398272 10563127)) (.spT (.lf 9368251 9368251) (.lf 10383033 10542808))) (.lf 14850891 14850891))) (.spC (.spT (.lf 19257890 19257890) (.lf 21248655 21640199)) (.spT (.lf 19230620 19230620) (.lf 21227884 21619428))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9352345 9352345) (.lf 10367851 10528017)) (.spT (.lf 9336508 9336508) (.lf 10347581 10512815))) (.lf 14821754 14821754)) (.spT (.spC (.spT (.lf 9320740 9320740) (.lf 10337535 10497830)) (.spT (.lf 9305040 9305040) (.lf 10317325 10482673))) (.lf 14792888 14792888))) (.spC (.spT (.lf 19203623 19203623) (.lf 21196884 21588073)) (.spT (.lf 19176894 19176894) (.lf 21176184 21567373)))) (.spT (.spC (.spT (.spC (.spT (.lf 9289409 9289409) (.lf 10308854 10472366)) (.spT (.lf 9273844 9273844) (.lf 10288778 10452291))) (.lf 14764291 14764291)) (.spT (.spC (.spT (.lf 9258347 9258347) (.lf 10278701 10436200)) (.spT (.lf 9242916 9242916) (.lf 10258665 10421172))) (.lf 14735958 14735958))) (.spC (.spT (.lf 19150429 19150429) (.lf 21155514 21541921)) (.spT (.lf 19124226 19124226) (.lf 21124555 21510961)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9227551 9227551) (.lf 10244605 10403797)) (.spT (.lf 9212251 9212251) (.lf 10229621 10388812))) (.lf 14707886 14707886)) (.spT (.spC (.spT (.lf 9197017 9197017) (.lf 10214709 10378989)) (.spT (.lf 9181848 9181848) (.lf 10199760 10359058))) (.lf 14680073 14680073))) (.spC (.spT (.lf 19098281 19098281) (.lf 21104028 21490200)) (.spT (.lf 19072591 19072591) (.lf 21083459 21459346)))) (.spT (.spC (.spT (.spC (.spT (.lf 9166744 9166744) (.lf 10184822 10344469)) (.spT (.lf 9151703 9151703) (.lf 10169910 10329557))) (.lf 14652513 14652513)) (.spT (.spC (.spT (.lf 9136726 9136726) (.lf 10155046 10313720)) (.spT (.lf 9121812 9121812) (.lf 10140164 10298838))) (.lf 14625205 14625205))) (.spC (.spT (.lf 19047151 19047151) (.lf 21045920 21438488)) (.spT (.lf 19021960 19021960) (.lf 21025348 21407629))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9106961 9106961) (.lf 10130333 10285490)) (.spT (.lf 9092172 9092172) (.lf 10110528 10265685))) (.lf 14598145 14598145)) (.spT (.spC (.spT (.lf 9077445 9077445) (.lf 10095759 10255948)) (.spT (.lf 9062780 9062780) (.lf 10085880 10241130))) (.lf 14571329 14571329))) (.spC (.spT (.lf 18997013 18997013) (.lf 21004995 21384799)) (.spT (.lf 18972308 18972308) (.lf 20984492 21364296)))) (.spT (.spC (.spT (.spC (.spT (.lf 9048176 9048176) (.lf 10071842 10227368)) (.spT (.lf 9033633 9033633) (.lf 10057096 10212621))) (.lf 14544755 14544755)) (.spT (.spC (.spT (.lf 9019151 9019151) (.lf 10042986 10196872)) (.spT (.lf 9004728 9004728) (.lf 10028296 10182182))) (.lf 14518419 14518419))) (.spC (.spT (.lf 18947841 18947841) (.lf 20953738 21338877)) (.spT (.lf 18923609 18923609) (.lf 20933296 21318435)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8990365 8990365) (.lf 10014155 10168912)) (.spT (.lf 8976062 8976062) (.lf 10004395 10154272))) (.lf 14492319 14492319)) (.spT (.spC (.spT (.lf 8961817 8961817) (.lf 9984912 10145227)) (.spT (.lf 8947632 8947632) (.lf 9970300 10125745))) (.lf 14466452 14466452))) (.spC (.spT (.lf 18899610 18899610) (.lf 20916063 21297771)) (.spT (.lf 18875840 18875840) (.lf 20885394 21267102)))) (.spT (.spC (.spT (.spC (.spT (.lf 8933504 8933504) (.lf 9960540 10114171)) (.spT (.lf 8919434 8919434) (.lf 9945956 10099587))) (.lf 14440814 14440814)) (.spT (.spC (.spT (.lf 8905422 8905422) (.lf 9931420 10084072)) (.spT (.lf 8891466 8891466) (.lf 9916865 10069516))) (.lf 14415403 14415403))) (.spC (.spT (.lf 18852296 18852296) (.lf 20875231 21251863)) (.spT (.lf 18828976 18828976) (.lf 20854845 21221284))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8877568 8877568) (.lf 9907187 10060170)) (.spT (.lf 8863726 8863726) (.lf 9887818 10040801))) (.lf 14390216 14390216)) (.spT (.spC (.spT (.lf 8849940 8849940) (.lf 9878778 10031811)) (.spT (.lf 8836210 8836210) (.lf 9864314 10017347))) (.lf 14365250 14365250))) (.spC (.spT (.lf 18805877 18805877) (.lf 20834474 21200655)) (.spT (.lf 18782996 18782996) (.lf 20803984 21180328)))) (.spT (.spC (.spT (.spC (.spT (.lf 8822536 8822536) (.lf 9850186 10002544)) (.spT (.lf 8808916 8808916) (.lf 9835764 9988122))) (.lf 14340503 14340503)) (.spT (.spC (.spT (.lf 8795351 8795351) (.lf 9826705 9977569)) (.spT (.lf 8781841 8781841) (.lf 9817127 9963203))) (.lf 14315971 14315971))) (.spC (.spT (.lf 18760330 18760330) (.lf 20783683 21161908)) (.spT (.lf 18737877 18737877) (.lf 20763406 21141631)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8768385 8768385) (.lf 9798130 9947190)) (.spT (.lf 8754982 8754982) (.lf 9788575 9937635))) (.lf 14291653 14291653)) (.spT (.spC (.spT (.lf 8741633 8741633) (.lf 9769524 9923452)) (.spT (.lf 8728338 8728338) (.lf 9759993 9909155))) (.lf 14267545 14267545))) (.spC (.spT (.lf 18715633 18715633) (.lf 20733379 21119194)) (.spT (.lf 18693597 18693597) (.lf 20723275 21098986)))) (.spT (.spC (.spT (.spC (.spT (.lf 8715095 8715095) (.lf 9745687 9896205)) (.spT (.lf 8701904 8701904) (.lf 9736170 9881929))) (.lf 14243645 14243645)) (.spT (.spC (.spT (.lf 8688766 8688766) (.lf 9719798 9870384)) (.spT (.lf 8675679 8675679) (.lf 9710311 9856153))) (.lf 14219950 14219950))) (.spC (.spT (.lf 18671766 18671766) (.lf 20702968 21068363)) (.spT (.lf 18650138 18650138) (.lf 20682810 21048204))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8662644 8662644) (.lf 9693907 9845889)) (.spT (.lf 8649660 8649660) (.lf 9684449 9831702))) (.lf 14196459 14196459)) (.spT (.spC (.spT (.lf 8636728 8636728) (.lf 9670272 9817589)) (.spT (.lf 8623846 8623846) (.lf 9660833 9808150))) (.lf 14173168 14173168))) (.spC (.spT (.lf 18628709 18628709) (.lf 20662434 21027546)) (.spT (.lf 18607477 18607477) (.lf 20642335 21007447)))) (.spT (.spC (.spT (.spC (.spT (.lf 8611014 8611014) (.lf 9646686 9795029)) (.spT (.lf 8598232 8598232) (.lf 9632562 9780905))) (.lf 14150075 14150075)) (.spT (.spC (.spT (.lf 8585500 8585500) (.lf 9623128 9770464)) (.spT (.lf 8572818 8572818) (.lf 9609031 9756368))) (.lf 14127178 14127178))) (.spC (.spT (.lf 18586441 18586441) (.lf 20618227 20995121)) (.spT (.lf 18565597 18565597) (.lf 20598052 20974946)))))) = true) :=
  ⟨c4_B0b_sub_24, c4_B0b_sub_25, c4_B0b_sub_26, c4_B0b_sub_27⟩
