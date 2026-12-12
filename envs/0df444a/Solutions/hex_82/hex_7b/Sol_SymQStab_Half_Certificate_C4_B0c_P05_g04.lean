-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P05_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:44:27.694797+00:00
-- url     : https://prove2.me/submissions/4357cc01-1c0b-4cd8-ba8f-4a2cd7db8b57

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

private theorem c4_B0c_sub_93_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11572374 11572374) (.lf 14124163 14124163)) (.spT (.lf 11552074 11552074) (.lf 14102939 14102939))) (.spC (.spT (.lf 16675953 16675953) (.lf 17687137 18215932)) (.spT (.lf 16653804 16653804) (.lf 17652659 18181454)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_93_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11531876 11531876) (.lf 14081826 14081826)) (.spT (.lf 11511780 11511780) (.lf 14060824 14060824))) (.spC (.spT (.lf 16631775 16631775) (.lf 17634288 18162917)) (.spT (.lf 16609867 16609867) (.lf 17608419 18137048)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_93_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23043179 23043179) (.lf 28145831 28145831)) (.spT (.lf 22994545 22994545) (.lf 28093535 28093535))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_93_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11491786 11491786) (.lf 14039932 14039932)) (.spT (.lf 11471892 11471892) (.lf 14019149 14019149))) (.spC (.spT (.lf 16588077 16588077) (.lf 17599863 18130287)) (.spT (.lf 16566405 16566405) (.lf 17574069 18104493)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_93_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11452098 11452098) (.lf 13998474 13998474)) (.spT (.lf 11432402 11432402) (.lf 13977907 13977907))) (.spC (.spT (.lf 16544851 16544851) (.lf 17548401 18078577)) (.spT (.lf 16523413 16523413) (.lf 17522683 18052859)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_93_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22946477 22946477) (.lf 28041877 28041877)) (.spT (.lf 22898967 22898967) (.lf 27990846 27990846))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_93_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11412805 11412805) (.lf 13957447 13957447)) (.spT (.lf 11393305 11393305) (.lf 13937093 13937093))) (.spC (.spT (.lf 16502090 16502090) (.lf 17498125 18027522)) (.spT (.lf 16480881 16480881) (.lf 17481087 18010484)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_93_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11373902 11373902) (.lf 13916844 13916844)) (.spT (.lf 11354595 11354595) (.lf 13896700 13896700))) (.spC (.spT (.lf 16459786 16459786) (.lf 17463949 17985865)) (.spT (.lf 16438804 16438804) (.lf 17446944 17977363)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_93_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22852006 22852006) (.lf 27940434 27940434)) (.spT (.lf 22805587 22805587) (.lf 27890632 27890632))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_93_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11335383 11335383) (.lf 13876659 13876659)) (.spT (.lf 11316266 11316266) (.lf 13856721 13856721))) (.spC (.spT (.lf 16417935 16417935) (.lf 17418453 17940943)) (.spT (.lf 16397176 16397176) (.lf 17401509 17923999)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_93_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11297243 11297243) (.lf 13836886 13836886)) (.spT (.lf 11278314 11278314) (.lf 13817151 13817151))) (.spC (.spT (.lf 16376528 16376528) (.lf 17374962 17897197)) (.spT (.lf 16355989 16355989) (.lf 17358002 17880237)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_93_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22759702 22759702) (.lf 27841430 27841430)) (.spT (.lf 22714342 22714342) (.lf 27792820 27792820))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_93 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11572374 11572374) (.lf 14124163 14124163)) (.spT (.lf 11552074 11552074) (.lf 14102939 14102939))) (.spC (.spT (.lf 16675953 16675953) (.lf 17687137 18215932)) (.spT (.lf 16653804 16653804) (.lf 17652659 18181454)))) (.spT (.spC (.spT (.lf 11531876 11531876) (.lf 14081826 14081826)) (.spT (.lf 11511780 11511780) (.lf 14060824 14060824))) (.spC (.spT (.lf 16631775 16631775) (.lf 17634288 18162917)) (.spT (.lf 16609867 16609867) (.lf 17608419 18137048))))) (.spC (.spT (.lf 23043179 23043179) (.lf 28145831 28145831)) (.spT (.lf 22994545 22994545) (.lf 28093535 28093535)))) (.spT (.spC (.spT (.spC (.spT (.lf 11491786 11491786) (.lf 14039932 14039932)) (.spT (.lf 11471892 11471892) (.lf 14019149 14019149))) (.spC (.spT (.lf 16588077 16588077) (.lf 17599863 18130287)) (.spT (.lf 16566405 16566405) (.lf 17574069 18104493)))) (.spT (.spC (.spT (.lf 11452098 11452098) (.lf 13998474 13998474)) (.spT (.lf 11432402 11432402) (.lf 13977907 13977907))) (.spC (.spT (.lf 16544851 16544851) (.lf 17548401 18078577)) (.spT (.lf 16523413 16523413) (.lf 17522683 18052859))))) (.spC (.spT (.lf 22946477 22946477) (.lf 28041877 28041877)) (.spT (.lf 22898967 22898967) (.lf 27990846 27990846))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11412805 11412805) (.lf 13957447 13957447)) (.spT (.lf 11393305 11393305) (.lf 13937093 13937093))) (.spC (.spT (.lf 16502090 16502090) (.lf 17498125 18027522)) (.spT (.lf 16480881 16480881) (.lf 17481087 18010484)))) (.spT (.spC (.spT (.lf 11373902 11373902) (.lf 13916844 13916844)) (.spT (.lf 11354595 11354595) (.lf 13896700 13896700))) (.spC (.spT (.lf 16459786 16459786) (.lf 17463949 17985865)) (.spT (.lf 16438804 16438804) (.lf 17446944 17977363))))) (.spC (.spT (.lf 22852006 22852006) (.lf 27940434 27940434)) (.spT (.lf 22805587 22805587) (.lf 27890632 27890632)))) (.spT (.spC (.spT (.spC (.spT (.lf 11335383 11335383) (.lf 13876659 13876659)) (.spT (.lf 11316266 11316266) (.lf 13856721 13856721))) (.spC (.spT (.lf 16417935 16417935) (.lf 17418453 17940943)) (.spT (.lf 16397176 16397176) (.lf 17401509 17923999)))) (.spT (.spC (.spT (.lf 11297243 11297243) (.lf 13836886 13836886)) (.spT (.lf 11278314 11278314) (.lf 13817151 13817151))) (.spC (.spT (.lf 16376528 16376528) (.lf 17374962 17897197)) (.spT (.lf 16355989 16355989) (.lf 17358002 17880237))))) (.spC (.spT (.lf 22759702 22759702) (.lf 27841430 27841430)) (.spT (.lf 22714342 22714342) (.lf 27792820 27792820)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩) (by decide +kernel) c4_B0c_sub_93_p0 c4_B0c_sub_93_p1) c4_B0c_sub_93_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩) (by decide +kernel) c4_B0c_sub_93_p3 c4_B0c_sub_93_p4) c4_B0c_sub_93_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩) (by decide +kernel) c4_B0c_sub_93_p6 c4_B0c_sub_93_p7) c4_B0c_sub_93_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩) (by decide +kernel) c4_B0c_sub_93_p9 c4_B0c_sub_93_p10) c4_B0c_sub_93_p11)))

private theorem c4_B0c_sub_94_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11259476 11259476) (.lf 13797518 13797518)) (.spT (.lf 11240731 11240731) (.lf 13777984 13777984))) (.spC (.spT (.lf 16335559 16335559) (.lf 17337920 17861935)) (.spT (.lf 16315238 16315238) (.lf 17312547 17836562)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_94_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11222077 11222077) (.lf 13758550 13758550)) (.spT (.lf 11203514 11203514) (.lf 13739215 13739215))) (.spC (.spT (.lf 16295023 16295023) (.lf 17295756 17818308)) (.spT (.lf 16274915 16274915) (.lf 17270457 17793009)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_94_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22669501 22669501) (.lf 27744794 27744794)) (.spT (.lf 22625170 22625170) (.lf 27697342 27697342))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_94_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11185041 11185041) (.lf 13719977 13719977)) (.spT (.lf 11166657 11166657) (.lf 13700836 13700836))) (.spC (.spT (.lf 16254913 16254913) (.lf 17248705 17776465)) (.spT (.lf 16235016 16235016) (.lf 17231861 17759620)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_94_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11148362 11148362) (.lf 13681792 13681792)) (.spT (.lf 11130154 11130154) (.lf 13662844 13662844))) (.spC (.spT (.lf 16215223 16215223) (.lf 17219909 17742729)) (.spT (.lf 16195533 16195533) (.lf 17194734 17717554)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_94_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22581343 22581343) (.lf 27650457 27650457)) (.spT (.lf 22538012 22538012) (.lf 27604130 27604130))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_94_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11112035 11112035) (.lf 13643991 13643991)) (.spT (.lf 11094002 11094002) (.lf 13625232 13625232))) (.spC (.spT (.lf 16175946 16175946) (.lf 17172991 17701069)) (.spT (.lf 16156461 16156461) (.lf 17156228 17684306)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_94_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11076055 11076055) (.lf 13606567 13606567)) (.spT (.lf 11058194 11058194) (.lf 13587995 13587995))) (.spC (.spT (.lf 16137078 16137078) (.lf 17131126 17658994)) (.spT (.lf 16117795 16117795) (.lf 17114404 17642273)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_94_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22495171 22495171) (.lf 27558354 27558354)) (.spT (.lf 22452811 22452811) (.lf 27513121 27513121))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_94_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11040418 11040418) (.lf 13569515 13569515)) (.spT (.lf 11022727 11022727) (.lf 13551128 13551128))) (.spC (.spT (.lf 16098612 16098612) (.lf 17097732 17626045)) (.spT (.lf 16079528 16079528) (.lf 17081051 17609364)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_94_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11005119 11005119) (.lf 13532831 13532831)) (.spT (.lf 10987595 10987595) (.lf 13514625 13514625))) (.spC (.spT (.lf 16060543 16060543) (.lf 17056010 17584114)) (.spT (.lf 16041656 16041656) (.lf 17039370 17567474)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_94_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22410928 22410928) (.lf 27468424 27468424)) (.spT (.lf 22369513 22369513) (.lf 27424254 27424254))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_94 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11259476 11259476) (.lf 13797518 13797518)) (.spT (.lf 11240731 11240731) (.lf 13777984 13777984))) (.spC (.spT (.lf 16335559 16335559) (.lf 17337920 17861935)) (.spT (.lf 16315238 16315238) (.lf 17312547 17836562)))) (.spT (.spC (.spT (.lf 11222077 11222077) (.lf 13758550 13758550)) (.spT (.lf 11203514 11203514) (.lf 13739215 13739215))) (.spC (.spT (.lf 16295023 16295023) (.lf 17295756 17818308)) (.spT (.lf 16274915 16274915) (.lf 17270457 17793009))))) (.spC (.spT (.lf 22669501 22669501) (.lf 27744794 27744794)) (.spT (.lf 22625170 22625170) (.lf 27697342 27697342)))) (.spT (.spC (.spT (.spC (.spT (.lf 11185041 11185041) (.lf 13719977 13719977)) (.spT (.lf 11166657 11166657) (.lf 13700836 13700836))) (.spC (.spT (.lf 16254913 16254913) (.lf 17248705 17776465)) (.spT (.lf 16235016 16235016) (.lf 17231861 17759620)))) (.spT (.spC (.spT (.lf 11148362 11148362) (.lf 13681792 13681792)) (.spT (.lf 11130154 11130154) (.lf 13662844 13662844))) (.spC (.spT (.lf 16215223 16215223) (.lf 17219909 17742729)) (.spT (.lf 16195533 16195533) (.lf 17194734 17717554))))) (.spC (.spT (.lf 22581343 22581343) (.lf 27650457 27650457)) (.spT (.lf 22538012 22538012) (.lf 27604130 27604130))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11112035 11112035) (.lf 13643991 13643991)) (.spT (.lf 11094002 11094002) (.lf 13625232 13625232))) (.spC (.spT (.lf 16175946 16175946) (.lf 17172991 17701069)) (.spT (.lf 16156461 16156461) (.lf 17156228 17684306)))) (.spT (.spC (.spT (.lf 11076055 11076055) (.lf 13606567 13606567)) (.spT (.lf 11058194 11058194) (.lf 13587995 13587995))) (.spC (.spT (.lf 16137078 16137078) (.lf 17131126 17658994)) (.spT (.lf 16117795 16117795) (.lf 17114404 17642273))))) (.spC (.spT (.lf 22495171 22495171) (.lf 27558354 27558354)) (.spT (.lf 22452811 22452811) (.lf 27513121 27513121)))) (.spT (.spC (.spT (.spC (.spT (.lf 11040418 11040418) (.lf 13569515 13569515)) (.spT (.lf 11022727 11022727) (.lf 13551128 13551128))) (.spC (.spT (.lf 16098612 16098612) (.lf 17097732 17626045)) (.spT (.lf 16079528 16079528) (.lf 17081051 17609364)))) (.spT (.spC (.spT (.lf 11005119 11005119) (.lf 13532831 13532831)) (.spT (.lf 10987595 10987595) (.lf 13514625 13514625))) (.spC (.spT (.lf 16060543 16060543) (.lf 17056010 17584114)) (.spT (.lf 16041656 16041656) (.lf 17039370 17567474))))) (.spC (.spT (.lf 22410928 22410928) (.lf 27468424 27468424)) (.spT (.lf 22369513 22369513) (.lf 27424254 27424254)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩) (by decide +kernel) c4_B0c_sub_94_p0 c4_B0c_sub_94_p1) c4_B0c_sub_94_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩) (by decide +kernel) c4_B0c_sub_94_p3 c4_B0c_sub_94_p4) c4_B0c_sub_94_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩) (by decide +kernel) c4_B0c_sub_94_p6 c4_B0c_sub_94_p7) c4_B0c_sub_94_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩) (by decide +kernel) c4_B0c_sub_94_p9 c4_B0c_sub_94_p10) c4_B0c_sub_94_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11572374 11572374) (.lf 14124163 14124163)) (.spT (.lf 11552074 11552074) (.lf 14102939 14102939))) (.spC (.spT (.lf 16675953 16675953) (.lf 17687137 18215932)) (.spT (.lf 16653804 16653804) (.lf 17652659 18181454)))) (.spT (.spC (.spT (.lf 11531876 11531876) (.lf 14081826 14081826)) (.spT (.lf 11511780 11511780) (.lf 14060824 14060824))) (.spC (.spT (.lf 16631775 16631775) (.lf 17634288 18162917)) (.spT (.lf 16609867 16609867) (.lf 17608419 18137048))))) (.spC (.spT (.lf 23043179 23043179) (.lf 28145831 28145831)) (.spT (.lf 22994545 22994545) (.lf 28093535 28093535)))) (.spT (.spC (.spT (.spC (.spT (.lf 11491786 11491786) (.lf 14039932 14039932)) (.spT (.lf 11471892 11471892) (.lf 14019149 14019149))) (.spC (.spT (.lf 16588077 16588077) (.lf 17599863 18130287)) (.spT (.lf 16566405 16566405) (.lf 17574069 18104493)))) (.spT (.spC (.spT (.lf 11452098 11452098) (.lf 13998474 13998474)) (.spT (.lf 11432402 11432402) (.lf 13977907 13977907))) (.spC (.spT (.lf 16544851 16544851) (.lf 17548401 18078577)) (.spT (.lf 16523413 16523413) (.lf 17522683 18052859))))) (.spC (.spT (.lf 22946477 22946477) (.lf 28041877 28041877)) (.spT (.lf 22898967 22898967) (.lf 27990846 27990846))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11412805 11412805) (.lf 13957447 13957447)) (.spT (.lf 11393305 11393305) (.lf 13937093 13937093))) (.spC (.spT (.lf 16502090 16502090) (.lf 17498125 18027522)) (.spT (.lf 16480881 16480881) (.lf 17481087 18010484)))) (.spT (.spC (.spT (.lf 11373902 11373902) (.lf 13916844 13916844)) (.spT (.lf 11354595 11354595) (.lf 13896700 13896700))) (.spC (.spT (.lf 16459786 16459786) (.lf 17463949 17985865)) (.spT (.lf 16438804 16438804) (.lf 17446944 17977363))))) (.spC (.spT (.lf 22852006 22852006) (.lf 27940434 27940434)) (.spT (.lf 22805587 22805587) (.lf 27890632 27890632)))) (.spT (.spC (.spT (.spC (.spT (.lf 11335383 11335383) (.lf 13876659 13876659)) (.spT (.lf 11316266 11316266) (.lf 13856721 13856721))) (.spC (.spT (.lf 16417935 16417935) (.lf 17418453 17940943)) (.spT (.lf 16397176 16397176) (.lf 17401509 17923999)))) (.spT (.spC (.spT (.lf 11297243 11297243) (.lf 13836886 13836886)) (.spT (.lf 11278314 11278314) (.lf 13817151 13817151))) (.spC (.spT (.lf 16376528 16376528) (.lf 17374962 17897197)) (.spT (.lf 16355989 16355989) (.lf 17358002 17880237))))) (.spC (.spT (.lf 22759702 22759702) (.lf 27841430 27841430)) (.spT (.lf 22714342 22714342) (.lf 27792820 27792820)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11259476 11259476) (.lf 13797518 13797518)) (.spT (.lf 11240731 11240731) (.lf 13777984 13777984))) (.spC (.spT (.lf 16335559 16335559) (.lf 17337920 17861935)) (.spT (.lf 16315238 16315238) (.lf 17312547 17836562)))) (.spT (.spC (.spT (.lf 11222077 11222077) (.lf 13758550 13758550)) (.spT (.lf 11203514 11203514) (.lf 13739215 13739215))) (.spC (.spT (.lf 16295023 16295023) (.lf 17295756 17818308)) (.spT (.lf 16274915 16274915) (.lf 17270457 17793009))))) (.spC (.spT (.lf 22669501 22669501) (.lf 27744794 27744794)) (.spT (.lf 22625170 22625170) (.lf 27697342 27697342)))) (.spT (.spC (.spT (.spC (.spT (.lf 11185041 11185041) (.lf 13719977 13719977)) (.spT (.lf 11166657 11166657) (.lf 13700836 13700836))) (.spC (.spT (.lf 16254913 16254913) (.lf 17248705 17776465)) (.spT (.lf 16235016 16235016) (.lf 17231861 17759620)))) (.spT (.spC (.spT (.lf 11148362 11148362) (.lf 13681792 13681792)) (.spT (.lf 11130154 11130154) (.lf 13662844 13662844))) (.spC (.spT (.lf 16215223 16215223) (.lf 17219909 17742729)) (.spT (.lf 16195533 16195533) (.lf 17194734 17717554))))) (.spC (.spT (.lf 22581343 22581343) (.lf 27650457 27650457)) (.spT (.lf 22538012 22538012) (.lf 27604130 27604130))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11112035 11112035) (.lf 13643991 13643991)) (.spT (.lf 11094002 11094002) (.lf 13625232 13625232))) (.spC (.spT (.lf 16175946 16175946) (.lf 17172991 17701069)) (.spT (.lf 16156461 16156461) (.lf 17156228 17684306)))) (.spT (.spC (.spT (.lf 11076055 11076055) (.lf 13606567 13606567)) (.spT (.lf 11058194 11058194) (.lf 13587995 13587995))) (.spC (.spT (.lf 16137078 16137078) (.lf 17131126 17658994)) (.spT (.lf 16117795 16117795) (.lf 17114404 17642273))))) (.spC (.spT (.lf 22495171 22495171) (.lf 27558354 27558354)) (.spT (.lf 22452811 22452811) (.lf 27513121 27513121)))) (.spT (.spC (.spT (.spC (.spT (.lf 11040418 11040418) (.lf 13569515 13569515)) (.spT (.lf 11022727 11022727) (.lf 13551128 13551128))) (.spC (.spT (.lf 16098612 16098612) (.lf 17097732 17626045)) (.spT (.lf 16079528 16079528) (.lf 17081051 17609364)))) (.spT (.spC (.spT (.lf 11005119 11005119) (.lf 13532831 13532831)) (.spT (.lf 10987595 10987595) (.lf 13514625 13514625))) (.spC (.spT (.lf 16060543 16060543) (.lf 17056010 17584114)) (.spT (.lf 16041656 16041656) (.lf 17039370 17567474))))) (.spC (.spT (.lf 22410928 22410928) (.lf 27468424 27468424)) (.spT (.lf 22369513 22369513) (.lf 27424254 27424254)))))) = true) :=
  ⟨c4_B0c_sub_93, c4_B0c_sub_94⟩
