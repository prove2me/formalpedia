-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P01_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:31:41.718827+00:00
-- url     : https://prove2.me/submissions/552199e0-31e1-44b2-9925-8bc895f81f1a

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

private theorem c4_B0b_sub_20_p0 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11772675 11772675) (.lf 16075377 16075377)) (.spT (.lf 11613512 11822816) (.lf 16033852 16033852))) (.spC (.spT (.lf 20378079 20378079) (.lf 22315832 22749985)) (.spT (.lf 20338814 20338814) (.lf 22283158 22717312)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_20_p1 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 11572487 11781782) (.lf 11572487 11781782)) (.lf 15992779 15992779)) (.spT (.spC (.lf 11544289 11720243) (.lf 11544289 11720243)) (.lf 15952149 15952149))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_20_p2 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20299996 20299996) (.lf 22231350 22664663)) (.spT (.lf 20261618 20261618) (.lf 22209618 22621200))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_20_p3 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423208619049648211772253702979584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 11510451 11687035) (.spT (.lf 10511627 10511627) (.lf 11493590 11681414))) (.lf 15911957 15911957)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_20_p4 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208619049648211772253702979584, 0, true⟩ ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10490342 10490342) (.lf 11471158 11663658)) (.spT (.lf 10469166 10469166) (.lf 11454346 11641243))) (.lf 15872195 15872195)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_20_p5 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20223675 20223675) (.lf 22177020 22588275)) (.spT (.lf 20186158 20186158) (.lf 22133748 22555821))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_20_p6 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423208628721054768689287100628992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10448095 10448095) (.lf 11434708 11619481)) (.spT (.lf 10427131 10427131) (.lf 11406914 11597245))) (.lf 15832856 15832856)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_20_p7 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208628721054768689287100628992, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10406272 10406272) (.lf 11395633 11579469)) (.spT (.lf 10385516 10385516) (.lf 11373462 11557299))) (.lf 15793935 15793935)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_20_p8 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20149061 20149061) (.lf 22101341 22519211)) (.spT (.lf 20112379 20112379) (.lf 22058259 22486899))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_20 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 11772675 11772675) (.lf 16075377 16075377)) (.spT (.lf 11613512 11822816) (.lf 16033852 16033852))) (.spC (.spT (.lf 20378079 20378079) (.lf 22315832 22749985)) (.spT (.lf 20338814 20338814) (.lf 22283158 22717312)))) (.spT (.spC (.spT (.spC (.lf 11572487 11781782) (.lf 11572487 11781782)) (.lf 15992779 15992779)) (.spT (.spC (.lf 11544289 11720243) (.lf 11544289 11720243)) (.lf 15952149 15952149))) (.spC (.spT (.lf 20299996 20299996) (.lf 22231350 22664663)) (.spT (.lf 20261618 20261618) (.lf 22209618 22621200))))) (.spC (.spT (.spC (.spT (.spC (.lf 11510451 11687035) (.spT (.lf 10511627 10511627) (.lf 11493590 11681414))) (.lf 15911957 15911957)) (.spT (.spC (.spT (.lf 10490342 10490342) (.lf 11471158 11663658)) (.spT (.lf 10469166 10469166) (.lf 11454346 11641243))) (.lf 15872195 15872195))) (.spC (.spT (.lf 20223675 20223675) (.lf 22177020 22588275)) (.spT (.lf 20186158 20186158) (.lf 22133748 22555821)))) (.spT (.spC (.spT (.spC (.spT (.lf 10448095 10448095) (.lf 11434708 11619481)) (.spT (.lf 10427131 10427131) (.lf 11406914 11597245))) (.lf 15832856 15832856)) (.spT (.spC (.spT (.lf 10406272 10406272) (.lf 11395633 11579469)) (.spT (.lf 10385516 10385516) (.lf 11373462 11557299))) (.lf 15793935 15793935))) (.spC (.spT (.lf 20149061 20149061) (.lf 22101341 22519211)) (.spT (.lf 20112379 20112379) (.lf 22058259 22486899)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩) (by decide +kernel) c4_B0b_sub_20_p0 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0b_sub_20_p1 c4_B0b_sub_20_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208619049648211772253702979584, 0, true⟩) (by decide +kernel) c4_B0b_sub_20_p3 c4_B0b_sub_20_p4) c4_B0b_sub_20_p5) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208628721054768689287100628992, 0, true⟩) (by decide +kernel) c4_B0b_sub_20_p6 c4_B0b_sub_20_p7) c4_B0b_sub_20_p8)))

private theorem c4_B0b_sub_21_p0 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208638392461325606320498278400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10364864 10364864) (.lf 11355534 11542705)) (.spT (.lf 10344315 10344315) (.lf 11333420 11520591))) (.lf 15755425 15755425)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_21_p1 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208638392461325606320498278400, 0, true⟩ ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10323868 10323868) (.lf 11316740 11493034)) (.spT (.lf 10303522 10303522) (.lf 11294701 11476505))) (.lf 15717320 15717320)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_21_p2 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20076103 20076103) (.lf 22030994 22452082)) (.spT (.lf 20040230 20040230) (.lf 21987964 22409053))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_21_p3 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423208648063867882523353895927808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10283276 10283276) (.lf 11271205 11453449)) (.spT (.lf 10263130 10263130) (.lf 11254718 11436962))) (.lf 15679613 15679613)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_21_p4 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208648063867882523353895927808, 0, true⟩ ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10243082 10243082) (.lf 11232750 11414053)) (.spT (.lf 10223133 10223133) (.lf 11216304 11397607))) (.lf 15642299 15642299)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_21_p5 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20004751 20004751) (.lf 21955818 22378869)) (.spT (.lf 19969661 19969661) (.lf 21923672 22336008))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_21_p6 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423208657735274439440387293577216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10203281 10203281) (.lf 11192855 11374428)) (.spT (.lf 10183526 10183526) (.lf 11176459 11358032))) (.lf 15605371 15605371)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_21_p7 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208657735274439440387293577216, 0, true⟩ ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10163867 10163867) (.lf 11154678 11337417)) (.spT (.lf 10144303 10144303) (.lf 11138331 11315620))) (.lf 15568825 15568825)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_21_p8 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19934955 19934955) (.lf 21891567 22305605)) (.spT (.lf 19900627 19900627) (.lf 21859546 22273584))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_21_p9 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423208667406680996357420691226624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10124834 10124834) (.lf 11122046 11296858)) (.spT (.lf 10105458 10105458) (.lf 11100302 11280550))) (.lf 15532654 15532654)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_21_p10 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208667406680996357420691226624, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10086176 10086176) (.lf 11075687 11257990)) (.spT (.lf 10066986 10066986) (.lf 11064892 11236400))) (.lf 15496853 15496853)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_21_p11 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19866670 19866670) (.lf 21829857 22243494)) (.spT (.lf 19833080 19833080) (.lf 21797911 22211548))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_21 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10364864 10364864) (.lf 11355534 11542705)) (.spT (.lf 10344315 10344315) (.lf 11333420 11520591))) (.lf 15755425 15755425)) (.spT (.spC (.spT (.lf 10323868 10323868) (.lf 11316740 11493034)) (.spT (.lf 10303522 10303522) (.lf 11294701 11476505))) (.lf 15717320 15717320))) (.spC (.spT (.lf 20076103 20076103) (.lf 22030994 22452082)) (.spT (.lf 20040230 20040230) (.lf 21987964 22409053)))) (.spT (.spC (.spT (.spC (.spT (.lf 10283276 10283276) (.lf 11271205 11453449)) (.spT (.lf 10263130 10263130) (.lf 11254718 11436962))) (.lf 15679613 15679613)) (.spT (.spC (.spT (.lf 10243082 10243082) (.lf 11232750 11414053)) (.spT (.lf 10223133 10223133) (.lf 11216304 11397607))) (.lf 15642299 15642299))) (.spC (.spT (.lf 20004751 20004751) (.lf 21955818 22378869)) (.spT (.lf 19969661 19969661) (.lf 21923672 22336008))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10203281 10203281) (.lf 11192855 11374428)) (.spT (.lf 10183526 10183526) (.lf 11176459 11358032))) (.lf 15605371 15605371)) (.spT (.spC (.spT (.lf 10163867 10163867) (.lf 11154678 11337417)) (.spT (.lf 10144303 10144303) (.lf 11138331 11315620))) (.lf 15568825 15568825))) (.spC (.spT (.lf 19934955 19934955) (.lf 21891567 22305605)) (.spT (.lf 19900627 19900627) (.lf 21859546 22273584)))) (.spT (.spC (.spT (.spC (.spT (.lf 10124834 10124834) (.lf 11122046 11296858)) (.spT (.lf 10105458 10105458) (.lf 11100302 11280550))) (.lf 15532654 15532654)) (.spT (.spC (.spT (.lf 10086176 10086176) (.lf 11075687 11257990)) (.spT (.lf 10066986 10066986) (.lf 11064892 11236400))) (.lf 15496853 15496853))) (.spC (.spT (.lf 19866670 19866670) (.lf 21829857 22243494)) (.spT (.lf 19833080 19833080) (.lf 21797911 22211548)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208638392461325606320498278400, 0, true⟩) (by decide +kernel) c4_B0b_sub_21_p0 c4_B0b_sub_21_p1) c4_B0b_sub_21_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208648063867882523353895927808, 0, true⟩) (by decide +kernel) c4_B0b_sub_21_p3 c4_B0b_sub_21_p4) c4_B0b_sub_21_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208657735274439440387293577216, 0, true⟩) (by decide +kernel) c4_B0b_sub_21_p6 c4_B0b_sub_21_p7) c4_B0b_sub_21_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208667406680996357420691226624, 0, true⟩) (by decide +kernel) c4_B0b_sub_21_p9 c4_B0b_sub_21_p10) c4_B0b_sub_21_p11)))

private theorem c4_B0b_sub_22_p0 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208677078087553274454088876032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10047889 10047889) (.lf 11047454 11228084)) (.spT (.lf 10028882 10028882) (.lf 11025940 11206570))) (.lf 15461417 15461417)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_22_p1 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208677078087553274454088876032, 0, true⟩ ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10009966 10009966) (.lf 11004426 11178708)) (.spT (.lf 9991140 9991140) (.lf 10988322 11162604))) (.lf 15426339 15426339)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_22_p2 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19799851 19799851) (.lf 21758422 22171536)) (.spT (.lf 19766977 19766977) (.lf 21737173 22139663))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_22_p3 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423208686749494110191487486525440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9972403 9972403) (.lf 10972239 11147013)) (.spT (.lf 9953754 9953754) (.lf 10950830 11125604))) (.lf 15391616 15391616)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_22_p4 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208686749494110191487486525440, 0, true⟩ ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9935194 9935194) (.lf 10934757 11110716)) (.spT (.lf 9916721 9916721) (.lf 10918747 11089370))) (.lf 15357242 15357242)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_22_p5 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19734455 19734455) (.lf 21696965 22107508)) (.spT (.lf 19702277 19702277) (.lf 21675766 22075710))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_22_p6 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423208696420900667108520884174848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9898335 9898335) (.lf 10897918 11072215)) (.spT (.lf 9880035 9880035) (.lf 10882024 11051023))) (.lf 15323211 15323211)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_22_p7 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208696420900667108520884174848, 0, true⟩ ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9861820 9861820) (.lf 10860767 11034105)) (.spT (.lf 9843690 9843690) (.lf 10844912 11018250))) (.lf 15289519 15289519)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_22_p8 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19670441 19670441) (.lf 21644107 22045839)) (.spT (.lf 19638939 19638939) (.lf 21612433 22014164))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_22_p9 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423208706092307224025554281824256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9825645 9825645) (.lf 10825140 11000958)) (.spT (.lf 9807683 9807683) (.lf 10803956 10979774))) (.lf 15256162 15256162)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_22_p10 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208706092307224025554281824256, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9789804 9789804) (.lf 10795609 10963149)) (.spT (.lf 9772008 9772008) (.lf 10774586 10942125))) (.lf 15223134 15223134)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_22_p11 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19607769 19607769) (.lf 21582916 21986411)) (.spT (.lf 19576924 19576924) (.lf 21551300 21954796))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_22 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10047889 10047889) (.lf 11047454 11228084)) (.spT (.lf 10028882 10028882) (.lf 11025940 11206570))) (.lf 15461417 15461417)) (.spT (.spC (.spT (.lf 10009966 10009966) (.lf 11004426 11178708)) (.spT (.lf 9991140 9991140) (.lf 10988322 11162604))) (.lf 15426339 15426339))) (.spC (.spT (.lf 19799851 19799851) (.lf 21758422 22171536)) (.spT (.lf 19766977 19766977) (.lf 21737173 22139663)))) (.spT (.spC (.spT (.spC (.spT (.lf 9972403 9972403) (.lf 10972239 11147013)) (.spT (.lf 9953754 9953754) (.lf 10950830 11125604))) (.lf 15391616 15391616)) (.spT (.spC (.spT (.lf 9935194 9935194) (.lf 10934757 11110716)) (.spT (.lf 9916721 9916721) (.lf 10918747 11089370))) (.lf 15357242 15357242))) (.spC (.spT (.lf 19734455 19734455) (.lf 21696965 22107508)) (.spT (.lf 19702277 19702277) (.lf 21675766 22075710))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9898335 9898335) (.lf 10897918 11072215)) (.spT (.lf 9880035 9880035) (.lf 10882024 11051023))) (.lf 15323211 15323211)) (.spT (.spC (.spT (.lf 9861820 9861820) (.lf 10860767 11034105)) (.spT (.lf 9843690 9843690) (.lf 10844912 11018250))) (.lf 15289519 15289519))) (.spC (.spT (.lf 19670441 19670441) (.lf 21644107 22045839)) (.spT (.lf 19638939 19638939) (.lf 21612433 22014164)))) (.spT (.spC (.spT (.spC (.spT (.lf 9825645 9825645) (.lf 10825140 11000958)) (.spT (.lf 9807683 9807683) (.lf 10803956 10979774))) (.lf 15256162 15256162)) (.spT (.spC (.spT (.lf 9789804 9789804) (.lf 10795609 10963149)) (.spT (.lf 9772008 9772008) (.lf 10774586 10942125))) (.lf 15223134 15223134))) (.spC (.spT (.lf 19607769 19607769) (.lf 21582916 21986411)) (.spT (.lf 19576924 19576924) (.lf 21551300 21954796)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208677078087553274454088876032, 0, true⟩) (by decide +kernel) c4_B0b_sub_22_p0 c4_B0b_sub_22_p1) c4_B0b_sub_22_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208686749494110191487486525440, 0, true⟩) (by decide +kernel) c4_B0b_sub_22_p3 c4_B0b_sub_22_p4) c4_B0b_sub_22_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208696420900667108520884174848, 0, true⟩) (by decide +kernel) c4_B0b_sub_22_p6 c4_B0b_sub_22_p7) c4_B0b_sub_22_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208706092307224025554281824256, 0, true⟩) (by decide +kernel) c4_B0b_sub_22_p9 c4_B0b_sub_22_p10) c4_B0b_sub_22_p11)))

private theorem c4_B0b_sub_23_p0 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208715763713780942587679473664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9754294 9754294) (.lf 10758847 10933071)) (.spT (.lf 9736662 9736662) (.lf 10737874 10912099))) (.lf 15190431 15190431)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_23_p1 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208715763713780942587679473664, 0, true⟩ ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9719110 9719110) (.lf 10722132 10896454)) (.spT (.lf 9701638 9701638) (.lf 10706441 10875533))) (.lf 15158048 15158048)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_23_p2 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19546401 19546401) (.lf 21519855 21922960)) (.spT (.lf 19516195 19516195) (.lf 21498860 21901965))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_23_p3 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423208725435120337859621077123072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9684247 9684247) (.lf 10688996 10863709)) (.spT (.lf 9666934 9666934) (.lf 10673353 10842853))) (.lf 15125981 15125981)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_23_p4 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208725435120337859621077123072, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9649700 9649700) (.lf 10657731 10826262)) (.spT (.lf 9632544 9632544) (.lf 10636915 10805446))) (.lf 15094225 15094225)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_23_p5 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19486302 19486302) (.lf 21469440 21872202)) (.spT (.lf 19456716 19456716) (.lf 21438006 21840768))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_23_p6 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208735106526894776654474772480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9615466 9615466) (.lf 10619493 10789633)) (.spT (.lf 9598465 9598465) (.lf 10603929 10774070))) (.lf 15062777 15062777)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_23_p7 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208735106526894776654474772480, 0, true⟩ ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9581540 9581540) (.lf 10593614 10757619)) (.spT (.lf 9564691 9564691) (.lf 10572904 10742086))) (.lf 15031631 15031631)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_23_p8 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19427434 19427434) (.lf 21408607 21811172)) (.spT (.lf 19398451 19398451) (.lf 21387690 21779797))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_23_p9 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423208744777933451693687872421888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9547918 9547918) (.lf 10559299 10726580)) (.spT (.lf 9531220 9531220) (.lf 10538736 10706016))) (.lf 15000784 15000784)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_23_p10 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208744777933451693687872421888, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9514596 9514596) (.lf 10528394 10695995)) (.spT (.lf 9498046 9498046) (.lf 10507891 10675492))) (.lf 14970232 14970232)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_23_p11 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19369764 19369764) (.lf 21345998 21748194)) (.spT (.lf 19341369 19341369) (.lf 21325153 21727348))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_23 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9754294 9754294) (.lf 10758847 10933071)) (.spT (.lf 9736662 9736662) (.lf 10737874 10912099))) (.lf 15190431 15190431)) (.spT (.spC (.spT (.lf 9719110 9719110) (.lf 10722132 10896454)) (.spT (.lf 9701638 9701638) (.lf 10706441 10875533))) (.lf 15158048 15158048))) (.spC (.spT (.lf 19546401 19546401) (.lf 21519855 21922960)) (.spT (.lf 19516195 19516195) (.lf 21498860 21901965)))) (.spT (.spC (.spT (.spC (.spT (.lf 9684247 9684247) (.lf 10688996 10863709)) (.spT (.lf 9666934 9666934) (.lf 10673353 10842853))) (.lf 15125981 15125981)) (.spT (.spC (.spT (.lf 9649700 9649700) (.lf 10657731 10826262)) (.spT (.lf 9632544 9632544) (.lf 10636915 10805446))) (.lf 15094225 15094225))) (.spC (.spT (.lf 19486302 19486302) (.lf 21469440 21872202)) (.spT (.lf 19456716 19456716) (.lf 21438006 21840768))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9615466 9615466) (.lf 10619493 10789633)) (.spT (.lf 9598465 9598465) (.lf 10603929 10774070))) (.lf 15062777 15062777)) (.spT (.spC (.spT (.lf 9581540 9581540) (.lf 10593614 10757619)) (.spT (.lf 9564691 9564691) (.lf 10572904 10742086))) (.lf 15031631 15031631))) (.spC (.spT (.lf 19427434 19427434) (.lf 21408607 21811172)) (.spT (.lf 19398451 19398451) (.lf 21387690 21779797)))) (.spT (.spC (.spT (.spC (.spT (.lf 9547918 9547918) (.lf 10559299 10726580)) (.spT (.lf 9531220 9531220) (.lf 10538736 10706016))) (.lf 15000784 15000784)) (.spT (.spC (.spT (.lf 9514596 9514596) (.lf 10528394 10695995)) (.spT (.lf 9498046 9498046) (.lf 10507891 10675492))) (.lf 14970232 14970232))) (.spC (.spT (.lf 19369764 19369764) (.lf 21345998 21748194)) (.spT (.lf 19341369 19341369) (.lf 21325153 21727348)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208715763713780942587679473664, 0, true⟩) (by decide +kernel) c4_B0b_sub_23_p0 c4_B0b_sub_23_p1) c4_B0b_sub_23_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208725435120337859621077123072, 0, true⟩) (by decide +kernel) c4_B0b_sub_23_p3 c4_B0b_sub_23_p4) c4_B0b_sub_23_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208735106526894776654474772480, 0, true⟩) (by decide +kernel) c4_B0b_sub_23_p6 c4_B0b_sub_23_p7) c4_B0b_sub_23_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208744777933451693687872421888, 0, true⟩) (by decide +kernel) c4_B0b_sub_23_p9 c4_B0b_sub_23_p10) c4_B0b_sub_23_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 11772675 11772675) (.lf 16075377 16075377)) (.spT (.lf 11613512 11822816) (.lf 16033852 16033852))) (.spC (.spT (.lf 20378079 20378079) (.lf 22315832 22749985)) (.spT (.lf 20338814 20338814) (.lf 22283158 22717312)))) (.spT (.spC (.spT (.spC (.lf 11572487 11781782) (.lf 11572487 11781782)) (.lf 15992779 15992779)) (.spT (.spC (.lf 11544289 11720243) (.lf 11544289 11720243)) (.lf 15952149 15952149))) (.spC (.spT (.lf 20299996 20299996) (.lf 22231350 22664663)) (.spT (.lf 20261618 20261618) (.lf 22209618 22621200))))) (.spC (.spT (.spC (.spT (.spC (.lf 11510451 11687035) (.spT (.lf 10511627 10511627) (.lf 11493590 11681414))) (.lf 15911957 15911957)) (.spT (.spC (.spT (.lf 10490342 10490342) (.lf 11471158 11663658)) (.spT (.lf 10469166 10469166) (.lf 11454346 11641243))) (.lf 15872195 15872195))) (.spC (.spT (.lf 20223675 20223675) (.lf 22177020 22588275)) (.spT (.lf 20186158 20186158) (.lf 22133748 22555821)))) (.spT (.spC (.spT (.spC (.spT (.lf 10448095 10448095) (.lf 11434708 11619481)) (.spT (.lf 10427131 10427131) (.lf 11406914 11597245))) (.lf 15832856 15832856)) (.spT (.spC (.spT (.lf 10406272 10406272) (.lf 11395633 11579469)) (.spT (.lf 10385516 10385516) (.lf 11373462 11557299))) (.lf 15793935 15793935))) (.spC (.spT (.lf 20149061 20149061) (.lf 22101341 22519211)) (.spT (.lf 20112379 20112379) (.lf 22058259 22486899)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10364864 10364864) (.lf 11355534 11542705)) (.spT (.lf 10344315 10344315) (.lf 11333420 11520591))) (.lf 15755425 15755425)) (.spT (.spC (.spT (.lf 10323868 10323868) (.lf 11316740 11493034)) (.spT (.lf 10303522 10303522) (.lf 11294701 11476505))) (.lf 15717320 15717320))) (.spC (.spT (.lf 20076103 20076103) (.lf 22030994 22452082)) (.spT (.lf 20040230 20040230) (.lf 21987964 22409053)))) (.spT (.spC (.spT (.spC (.spT (.lf 10283276 10283276) (.lf 11271205 11453449)) (.spT (.lf 10263130 10263130) (.lf 11254718 11436962))) (.lf 15679613 15679613)) (.spT (.spC (.spT (.lf 10243082 10243082) (.lf 11232750 11414053)) (.spT (.lf 10223133 10223133) (.lf 11216304 11397607))) (.lf 15642299 15642299))) (.spC (.spT (.lf 20004751 20004751) (.lf 21955818 22378869)) (.spT (.lf 19969661 19969661) (.lf 21923672 22336008))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10203281 10203281) (.lf 11192855 11374428)) (.spT (.lf 10183526 10183526) (.lf 11176459 11358032))) (.lf 15605371 15605371)) (.spT (.spC (.spT (.lf 10163867 10163867) (.lf 11154678 11337417)) (.spT (.lf 10144303 10144303) (.lf 11138331 11315620))) (.lf 15568825 15568825))) (.spC (.spT (.lf 19934955 19934955) (.lf 21891567 22305605)) (.spT (.lf 19900627 19900627) (.lf 21859546 22273584)))) (.spT (.spC (.spT (.spC (.spT (.lf 10124834 10124834) (.lf 11122046 11296858)) (.spT (.lf 10105458 10105458) (.lf 11100302 11280550))) (.lf 15532654 15532654)) (.spT (.spC (.spT (.lf 10086176 10086176) (.lf 11075687 11257990)) (.spT (.lf 10066986 10066986) (.lf 11064892 11236400))) (.lf 15496853 15496853))) (.spC (.spT (.lf 19866670 19866670) (.lf 21829857 22243494)) (.spT (.lf 19833080 19833080) (.lf 21797911 22211548)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10047889 10047889) (.lf 11047454 11228084)) (.spT (.lf 10028882 10028882) (.lf 11025940 11206570))) (.lf 15461417 15461417)) (.spT (.spC (.spT (.lf 10009966 10009966) (.lf 11004426 11178708)) (.spT (.lf 9991140 9991140) (.lf 10988322 11162604))) (.lf 15426339 15426339))) (.spC (.spT (.lf 19799851 19799851) (.lf 21758422 22171536)) (.spT (.lf 19766977 19766977) (.lf 21737173 22139663)))) (.spT (.spC (.spT (.spC (.spT (.lf 9972403 9972403) (.lf 10972239 11147013)) (.spT (.lf 9953754 9953754) (.lf 10950830 11125604))) (.lf 15391616 15391616)) (.spT (.spC (.spT (.lf 9935194 9935194) (.lf 10934757 11110716)) (.spT (.lf 9916721 9916721) (.lf 10918747 11089370))) (.lf 15357242 15357242))) (.spC (.spT (.lf 19734455 19734455) (.lf 21696965 22107508)) (.spT (.lf 19702277 19702277) (.lf 21675766 22075710))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9898335 9898335) (.lf 10897918 11072215)) (.spT (.lf 9880035 9880035) (.lf 10882024 11051023))) (.lf 15323211 15323211)) (.spT (.spC (.spT (.lf 9861820 9861820) (.lf 10860767 11034105)) (.spT (.lf 9843690 9843690) (.lf 10844912 11018250))) (.lf 15289519 15289519))) (.spC (.spT (.lf 19670441 19670441) (.lf 21644107 22045839)) (.spT (.lf 19638939 19638939) (.lf 21612433 22014164)))) (.spT (.spC (.spT (.spC (.spT (.lf 9825645 9825645) (.lf 10825140 11000958)) (.spT (.lf 9807683 9807683) (.lf 10803956 10979774))) (.lf 15256162 15256162)) (.spT (.spC (.spT (.lf 9789804 9789804) (.lf 10795609 10963149)) (.spT (.lf 9772008 9772008) (.lf 10774586 10942125))) (.lf 15223134 15223134))) (.spC (.spT (.lf 19607769 19607769) (.lf 21582916 21986411)) (.spT (.lf 19576924 19576924) (.lf 21551300 21954796)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9754294 9754294) (.lf 10758847 10933071)) (.spT (.lf 9736662 9736662) (.lf 10737874 10912099))) (.lf 15190431 15190431)) (.spT (.spC (.spT (.lf 9719110 9719110) (.lf 10722132 10896454)) (.spT (.lf 9701638 9701638) (.lf 10706441 10875533))) (.lf 15158048 15158048))) (.spC (.spT (.lf 19546401 19546401) (.lf 21519855 21922960)) (.spT (.lf 19516195 19516195) (.lf 21498860 21901965)))) (.spT (.spC (.spT (.spC (.spT (.lf 9684247 9684247) (.lf 10688996 10863709)) (.spT (.lf 9666934 9666934) (.lf 10673353 10842853))) (.lf 15125981 15125981)) (.spT (.spC (.spT (.lf 9649700 9649700) (.lf 10657731 10826262)) (.spT (.lf 9632544 9632544) (.lf 10636915 10805446))) (.lf 15094225 15094225))) (.spC (.spT (.lf 19486302 19486302) (.lf 21469440 21872202)) (.spT (.lf 19456716 19456716) (.lf 21438006 21840768))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9615466 9615466) (.lf 10619493 10789633)) (.spT (.lf 9598465 9598465) (.lf 10603929 10774070))) (.lf 15062777 15062777)) (.spT (.spC (.spT (.lf 9581540 9581540) (.lf 10593614 10757619)) (.spT (.lf 9564691 9564691) (.lf 10572904 10742086))) (.lf 15031631 15031631))) (.spC (.spT (.lf 19427434 19427434) (.lf 21408607 21811172)) (.spT (.lf 19398451 19398451) (.lf 21387690 21779797)))) (.spT (.spC (.spT (.spC (.spT (.lf 9547918 9547918) (.lf 10559299 10726580)) (.spT (.lf 9531220 9531220) (.lf 10538736 10706016))) (.lf 15000784 15000784)) (.spT (.spC (.spT (.lf 9514596 9514596) (.lf 10528394 10695995)) (.spT (.lf 9498046 9498046) (.lf 10507891 10675492))) (.lf 14970232 14970232))) (.spC (.spT (.lf 19369764 19369764) (.lf 21345998 21748194)) (.spT (.lf 19341369 19341369) (.lf 21325153 21727348)))))) = true) :=
  ⟨c4_B0b_sub_20, c4_B0b_sub_21, c4_B0b_sub_22, c4_B0b_sub_23⟩
