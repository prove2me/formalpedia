-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P03_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:34:28.535202+00:00
-- url     : https://prove2.me/submissions/2ca6e32c-1aec-477d-88ea-9e9681260d14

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_58_p0 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9900174 9900174) (.lf 10721828 11880050)) (.spT (.lf 9887349 9887349) (.lf 10711378 11869600))) (.lf 17059559 17059559)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_58_p1 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9874575 9874575) (.lf 10690518 11849312)) (.spT (.lf 9861851 9861851) (.lf 10685303 11838883))) (.lf 17040159 17040159)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_58_p2 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22792203 22792203) (.lf 24253754 26906606)) (.spT (.lf 22777720 22777720) (.lf 24253754 26906606))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_58_p3 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9849178 9849178) (.lf 10669658 11823062)) (.spT (.lf 9836555 9836555) (.lf 10659249 11812653))) (.lf 17020951 17020951)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_58_p4 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9823982 9823982) (.lf 10648850 11802549)) (.spT (.lf 9811458 9811458) (.lf 10638451 11792150))) (.lf 17001934 17001934)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_58_p5 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22763423 22763423) (.lf 24230091 26881749)) (.spT (.lf 22749310 22749310) (.lf 24230091 26881749))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_58_p6 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9798983 9798983) (.lf 10622877 11778775)) (.spT (.lf 9786557 9786557) (.lf 10612493 11768391))) (.lf 16983105 16983105)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_58_p7 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9774180 9774180) (.lf 10602139 11758607)) (.spT (.lf 9761851 9761851) (.lf 10581412 11727516))) (.lf 16964462 16964462)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_58_p8 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22735378 22735378) (.lf 24206429 26856930)) (.spT (.lf 22721625 22721625) (.lf 24206429 26856930))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_58_p9 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9749570 9749570) (.lf 10581447 11731656)) (.spT (.lf 9737337 9737337) (.lf 10571104 11721313))) (.lf 15991527 17754439)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_58_p10 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9725151 9725151) (.lf 10560760 11715095)) (.spT (.lf 9713013 9713013) (.lf 10540093 11684094))) (.lf 15975880 17731984)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_58_p11 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22708049 22708049) (.lf 24182796 26841556)) (.spT (.lf 22694648 22694648) (.lf 24171005 26829765))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_58 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9900174 9900174) (.lf 10721828 11880050)) (.spT (.lf 9887349 9887349) (.lf 10711378 11869600))) (.lf 17059559 17059559)) (.spT (.spC (.spT (.lf 9874575 9874575) (.lf 10690518 11849312)) (.spT (.lf 9861851 9861851) (.lf 10685303 11838883))) (.lf 17040159 17040159))) (.spC (.spT (.lf 22792203 22792203) (.lf 24253754 26906606)) (.spT (.lf 22777720 22777720) (.lf 24253754 26906606)))) (.spT (.spC (.spT (.spC (.spT (.lf 9849178 9849178) (.lf 10669658 11823062)) (.spT (.lf 9836555 9836555) (.lf 10659249 11812653))) (.lf 17020951 17020951)) (.spT (.spC (.spT (.lf 9823982 9823982) (.lf 10648850 11802549)) (.spT (.lf 9811458 9811458) (.lf 10638451 11792150))) (.lf 17001934 17001934))) (.spC (.spT (.lf 22763423 22763423) (.lf 24230091 26881749)) (.spT (.lf 22749310 22749310) (.lf 24230091 26881749))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9798983 9798983) (.lf 10622877 11778775)) (.spT (.lf 9786557 9786557) (.lf 10612493 11768391))) (.lf 16983105 16983105)) (.spT (.spC (.spT (.lf 9774180 9774180) (.lf 10602139 11758607)) (.spT (.lf 9761851 9761851) (.lf 10581412 11727516))) (.lf 16964462 16964462))) (.spC (.spT (.lf 22735378 22735378) (.lf 24206429 26856930)) (.spT (.lf 22721625 22721625) (.lf 24206429 26856930)))) (.spT (.spC (.spT (.spC (.spT (.lf 9749570 9749570) (.lf 10581447 11731656)) (.spT (.lf 9737337 9737337) (.lf 10571104 11721313))) (.lf 15991527 17754439)) (.spT (.spC (.spT (.lf 9725151 9725151) (.lf 10560760 11715095)) (.spT (.lf 9713013 9713013) (.lf 10540093 11684094))) (.lf 15975880 17731984))) (.spC (.spT (.lf 22708049 22708049) (.lf 24182796 26841556)) (.spT (.lf 22694648 22694648) (.lf 24171005 26829765)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩) (by decide +kernel) c4_B2a_sub_58_p0 c4_B2a_sub_58_p1) c4_B2a_sub_58_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩) (by decide +kernel) c4_B2a_sub_58_p3 c4_B2a_sub_58_p4) c4_B2a_sub_58_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩) (by decide +kernel) c4_B2a_sub_58_p6 c4_B2a_sub_58_p7) c4_B2a_sub_58_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩) (by decide +kernel) c4_B2a_sub_58_p9 c4_B2a_sub_58_p10) c4_B2a_sub_58_p11)))

private theorem c4_B2a_sub_59_p0 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39793827 39793827) (.lf 41925576 47623605)) (.spT (.lf 39672877 39672877) (.lf 41823318 47500896))) (.spC (.spT (.lf 39556839 39556839) (.lf 41741870 47358273)) (.spT (.lf 39445490 39445490) (.lf 41660423 47276825)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_59_p1 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39338621 39338621) (.lf 41579173 47154930)) (.spT (.lf 39236035 39236035) (.lf 41498043 47053518))) (.spC (.spT (.lf 39137545 39137545) (.lf 41417071 46911817)) (.spT (.lf 39042976 39042976) (.lf 41356460 46831003)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_59_p2 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38952164 38952164) (.lf 41296082 46749984)) (.spT (.lf 38864950 38864950) (.lf 41235619 46669367))) (.spC (.spT (.lf 38781187 38781187) (.lf 41175333 46568812)) (.spT (.lf 38700734 38700734) (.lf 41115047 46488431)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_59_p3 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38623460 38623460) (.lf 41074817 46408069)) (.spT (.lf 38549238 38549238) (.lf 41014707 46327923))) (.spC (.spT (.lf 38477948 38477948) (.lf 40974673 46267852)) (.spT (.lf 38409478 38409478) (.lf 40934679 46187863)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_59_p4 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38343719 38343719) (.lf 40876074 46109937)) (.spT (.lf 38280570 38280570) (.lf 40836156 46050060))) (.spC (.spT (.lf 38219932 38219932) (.lf 40796316 45990241)) (.spT (.lf 38161714 38161714) (.lf 40776396 45930481)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_59_p5 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38105828 38105828) (.lf 40736595 45890679)) (.spT (.lf 38052188 38052188) (.lf 40696832 45831036))) (.spC (.spT (.lf 38000716 38000716) (.lf 40676980 45771479)) (.spT (.lf 37951335 37951335) (.lf 40637276 45731775)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_59_p6 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37903972 37903972) (.lf 40617598 45672470)) (.spT (.lf 37858557 37858557) (.lf 40597775 45632824))) (.spC (.spT (.lf 37815024 37815024) (.lf 40577932 45593158)) (.spT (.lf 37773310 37773310) (.lf 40558128 45553550)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_59_p7 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37733353 37733353) (.lf 40538344 45513943)) (.spT (.lf 37695096 37695096) (.lf 40518559 45474374))) (.spC (.spT (.lf 37658483 37658483) (.lf 40498756 45434786)) (.spT (.lf 37623461 37623461) (.lf 40478991 45415021)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_59 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39793827 39793827) (.lf 41925576 47623605)) (.spT (.lf 39672877 39672877) (.lf 41823318 47500896))) (.spC (.spT (.lf 39556839 39556839) (.lf 41741870 47358273)) (.spT (.lf 39445490 39445490) (.lf 41660423 47276825)))) (.spC (.spC (.spT (.lf 39338621 39338621) (.lf 41579173 47154930)) (.spT (.lf 39236035 39236035) (.lf 41498043 47053518))) (.spC (.spT (.lf 39137545 39137545) (.lf 41417071 46911817)) (.spT (.lf 39042976 39042976) (.lf 41356460 46831003))))) (.spC (.spC (.spC (.spT (.lf 38952164 38952164) (.lf 41296082 46749984)) (.spT (.lf 38864950 38864950) (.lf 41235619 46669367))) (.spC (.spT (.lf 38781187 38781187) (.lf 41175333 46568812)) (.spT (.lf 38700734 38700734) (.lf 41115047 46488431)))) (.spC (.spC (.spT (.lf 38623460 38623460) (.lf 41074817 46408069)) (.spT (.lf 38549238 38549238) (.lf 41014707 46327923))) (.spC (.spT (.lf 38477948 38477948) (.lf 40974673 46267852)) (.spT (.lf 38409478 38409478) (.lf 40934679 46187863)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38343719 38343719) (.lf 40876074 46109937)) (.spT (.lf 38280570 38280570) (.lf 40836156 46050060))) (.spC (.spT (.lf 38219932 38219932) (.lf 40796316 45990241)) (.spT (.lf 38161714 38161714) (.lf 40776396 45930481)))) (.spC (.spC (.spT (.lf 38105828 38105828) (.lf 40736595 45890679)) (.spT (.lf 38052188 38052188) (.lf 40696832 45831036))) (.spC (.spT (.lf 38000716 38000716) (.lf 40676980 45771479)) (.spT (.lf 37951335 37951335) (.lf 40637276 45731775))))) (.spC (.spC (.spC (.spT (.lf 37903972 37903972) (.lf 40617598 45672470)) (.spT (.lf 37858557 37858557) (.lf 40597775 45632824))) (.spC (.spT (.lf 37815024 37815024) (.lf 40577932 45593158)) (.spT (.lf 37773310 37773310) (.lf 40558128 45553550)))) (.spC (.spC (.spT (.lf 37733353 37733353) (.lf 40538344 45513943)) (.spT (.lf 37695096 37695096) (.lf 40518559 45474374))) (.spC (.spT (.lf 37658483 37658483) (.lf 40498756 45434786)) (.spT (.lf 37623461 37623461) (.lf 40478991 45415021))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B2a_sub_59_p0 c4_B2a_sub_59_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B2a_sub_59_p2 c4_B2a_sub_59_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) c4_B2a_sub_59_p4 c4_B2a_sub_59_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) c4_B2a_sub_59_p6 c4_B2a_sub_59_p7)))

private theorem c4_B2a_sub_60_p0 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37589978 37589978) (.lf 40463127 45381104)) (.spT (.lf 37557987 37557987) (.lf 40443369 45341589))) (.spC (.spT (.lf 37527439 37527439) (.lf 40443369 45321841)) (.spT (.lf 37498290 37498290) (.lf 40423631 45282365)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_60_p1 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37470497 37470497) (.lf 40423651 45262685)) (.spT (.lf 37444018 37444018) (.lf 40403912 45242947))) (.spC (.spT (.lf 37418814 37418814) (.lf 40403922 45223228)) (.spT (.lf 37394846 37394846) (.lf 40403922 45203499)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_60_p2 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37372078 37372078) (.lf 40403912 45183742)) (.spT (.lf 37350475 37350475) (.lf 40384194 45164023))) (.spC (.spT (.lf 37330001 37330001) (.lf 40384194 45144304)) (.spT (.lf 37310626 37310626) (.lf 40384194 45124585)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_60_p3 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37292317 37292317) (.lf 40384194 45104867)) (.spT (.lf 37275043 37275043) (.lf 40384194 45085148))) (.spC (.spT (.lf 37258777 37258777) (.lf 40384194 45085148)) (.spT (.lf 37243489 37243489) (.lf 40384194 45065429)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_60_p4 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37229153 37229153) (.lf 40384165 45065573)) (.spT (.lf 37215742 37215742) (.lf 40384165 45045854))) (.spC (.spT (.lf 37203232 37203232) (.lf 40384165 45026135)) (.spT (.lf 37191598 37191598) (.lf 40403884 45026135)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_60_p5 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37180816 37180816) (.lf 40403893 45026126)) (.spT (.lf 37170864 37170864) (.lf 40403893 45006397))) (.spC (.spT (.lf 37161720 37161720) (.lf 40423622 45006397)) (.spT (.lf 37153364 37153364) (.lf 40423622 45006397)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_60_p6 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37145774 37145774) (.lf 40423602 45006397)) (.spT (.lf 37138931 37138931) (.lf 40443350 45006397))) (.spC (.spT (.lf 37132816 37132816) (.lf 40443350 44986650)) (.spT (.lf 37127410 37127410) (.lf 40463098 44986650)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_60_p7 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37122696 37122696) (.lf 40463098 44986650)) (.spT (.lf 37118657 37118657) (.lf 40482855 44986650))) (.spC (.spT (.lf 37115275 37115275) (.lf 40482855 44986640)) (.spT (.lf 37112535 37112535) (.lf 40502632 45006417)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_60 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 37589978 37589978) (.lf 40463127 45381104)) (.spT (.lf 37557987 37557987) (.lf 40443369 45341589))) (.spC (.spT (.lf 37527439 37527439) (.lf 40443369 45321841)) (.spT (.lf 37498290 37498290) (.lf 40423631 45282365)))) (.spC (.spC (.spT (.lf 37470497 37470497) (.lf 40423651 45262685)) (.spT (.lf 37444018 37444018) (.lf 40403912 45242947))) (.spC (.spT (.lf 37418814 37418814) (.lf 40403922 45223228)) (.spT (.lf 37394846 37394846) (.lf 40403922 45203499))))) (.spC (.spC (.spC (.spT (.lf 37372078 37372078) (.lf 40403912 45183742)) (.spT (.lf 37350475 37350475) (.lf 40384194 45164023))) (.spC (.spT (.lf 37330001 37330001) (.lf 40384194 45144304)) (.spT (.lf 37310626 37310626) (.lf 40384194 45124585)))) (.spC (.spC (.spT (.lf 37292317 37292317) (.lf 40384194 45104867)) (.spT (.lf 37275043 37275043) (.lf 40384194 45085148))) (.spC (.spT (.lf 37258777 37258777) (.lf 40384194 45085148)) (.spT (.lf 37243489 37243489) (.lf 40384194 45065429)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37229153 37229153) (.lf 40384165 45065573)) (.spT (.lf 37215742 37215742) (.lf 40384165 45045854))) (.spC (.spT (.lf 37203232 37203232) (.lf 40384165 45026135)) (.spT (.lf 37191598 37191598) (.lf 40403884 45026135)))) (.spC (.spC (.spT (.lf 37180816 37180816) (.lf 40403893 45026126)) (.spT (.lf 37170864 37170864) (.lf 40403893 45006397))) (.spC (.spT (.lf 37161720 37161720) (.lf 40423622 45006397)) (.spT (.lf 37153364 37153364) (.lf 40423622 45006397))))) (.spC (.spC (.spC (.spT (.lf 37145774 37145774) (.lf 40423602 45006397)) (.spT (.lf 37138931 37138931) (.lf 40443350 45006397))) (.spC (.spT (.lf 37132816 37132816) (.lf 40443350 44986650)) (.spT (.lf 37127410 37127410) (.lf 40463098 44986650)))) (.spC (.spC (.spT (.lf 37122696 37122696) (.lf 40463098 44986650)) (.spT (.lf 37118657 37118657) (.lf 40482855 44986650))) (.spC (.spT (.lf 37115275 37115275) (.lf 40482855 44986640)) (.spT (.lf 37112535 37112535) (.lf 40502632 45006417))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) c4_B2a_sub_60_p0 c4_B2a_sub_60_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) c4_B2a_sub_60_p2 c4_B2a_sub_60_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) c4_B2a_sub_60_p4 c4_B2a_sub_60_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) c4_B2a_sub_60_p6 c4_B2a_sub_60_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9900174 9900174) (.lf 10721828 11880050)) (.spT (.lf 9887349 9887349) (.lf 10711378 11869600))) (.lf 17059559 17059559)) (.spT (.spC (.spT (.lf 9874575 9874575) (.lf 10690518 11849312)) (.spT (.lf 9861851 9861851) (.lf 10685303 11838883))) (.lf 17040159 17040159))) (.spC (.spT (.lf 22792203 22792203) (.lf 24253754 26906606)) (.spT (.lf 22777720 22777720) (.lf 24253754 26906606)))) (.spT (.spC (.spT (.spC (.spT (.lf 9849178 9849178) (.lf 10669658 11823062)) (.spT (.lf 9836555 9836555) (.lf 10659249 11812653))) (.lf 17020951 17020951)) (.spT (.spC (.spT (.lf 9823982 9823982) (.lf 10648850 11802549)) (.spT (.lf 9811458 9811458) (.lf 10638451 11792150))) (.lf 17001934 17001934))) (.spC (.spT (.lf 22763423 22763423) (.lf 24230091 26881749)) (.spT (.lf 22749310 22749310) (.lf 24230091 26881749))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9798983 9798983) (.lf 10622877 11778775)) (.spT (.lf 9786557 9786557) (.lf 10612493 11768391))) (.lf 16983105 16983105)) (.spT (.spC (.spT (.lf 9774180 9774180) (.lf 10602139 11758607)) (.spT (.lf 9761851 9761851) (.lf 10581412 11727516))) (.lf 16964462 16964462))) (.spC (.spT (.lf 22735378 22735378) (.lf 24206429 26856930)) (.spT (.lf 22721625 22721625) (.lf 24206429 26856930)))) (.spT (.spC (.spT (.spC (.spT (.lf 9749570 9749570) (.lf 10581447 11731656)) (.spT (.lf 9737337 9737337) (.lf 10571104 11721313))) (.lf 15991527 17754439)) (.spT (.spC (.spT (.lf 9725151 9725151) (.lf 10560760 11715095)) (.spT (.lf 9713013 9713013) (.lf 10540093 11684094))) (.lf 15975880 17731984))) (.spC (.spT (.lf 22708049 22708049) (.lf 24182796 26841556)) (.spT (.lf 22694648 22694648) (.lf 24171005 26829765)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39793827 39793827) (.lf 41925576 47623605)) (.spT (.lf 39672877 39672877) (.lf 41823318 47500896))) (.spC (.spT (.lf 39556839 39556839) (.lf 41741870 47358273)) (.spT (.lf 39445490 39445490) (.lf 41660423 47276825)))) (.spC (.spC (.spT (.lf 39338621 39338621) (.lf 41579173 47154930)) (.spT (.lf 39236035 39236035) (.lf 41498043 47053518))) (.spC (.spT (.lf 39137545 39137545) (.lf 41417071 46911817)) (.spT (.lf 39042976 39042976) (.lf 41356460 46831003))))) (.spC (.spC (.spC (.spT (.lf 38952164 38952164) (.lf 41296082 46749984)) (.spT (.lf 38864950 38864950) (.lf 41235619 46669367))) (.spC (.spT (.lf 38781187 38781187) (.lf 41175333 46568812)) (.spT (.lf 38700734 38700734) (.lf 41115047 46488431)))) (.spC (.spC (.spT (.lf 38623460 38623460) (.lf 41074817 46408069)) (.spT (.lf 38549238 38549238) (.lf 41014707 46327923))) (.spC (.spT (.lf 38477948 38477948) (.lf 40974673 46267852)) (.spT (.lf 38409478 38409478) (.lf 40934679 46187863)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38343719 38343719) (.lf 40876074 46109937)) (.spT (.lf 38280570 38280570) (.lf 40836156 46050060))) (.spC (.spT (.lf 38219932 38219932) (.lf 40796316 45990241)) (.spT (.lf 38161714 38161714) (.lf 40776396 45930481)))) (.spC (.spC (.spT (.lf 38105828 38105828) (.lf 40736595 45890679)) (.spT (.lf 38052188 38052188) (.lf 40696832 45831036))) (.spC (.spT (.lf 38000716 38000716) (.lf 40676980 45771479)) (.spT (.lf 37951335 37951335) (.lf 40637276 45731775))))) (.spC (.spC (.spC (.spT (.lf 37903972 37903972) (.lf 40617598 45672470)) (.spT (.lf 37858557 37858557) (.lf 40597775 45632824))) (.spC (.spT (.lf 37815024 37815024) (.lf 40577932 45593158)) (.spT (.lf 37773310 37773310) (.lf 40558128 45553550)))) (.spC (.spC (.spT (.lf 37733353 37733353) (.lf 40538344 45513943)) (.spT (.lf 37695096 37695096) (.lf 40518559 45474374))) (.spC (.spT (.lf 37658483 37658483) (.lf 40498756 45434786)) (.spT (.lf 37623461 37623461) (.lf 40478991 45415021))))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 37589978 37589978) (.lf 40463127 45381104)) (.spT (.lf 37557987 37557987) (.lf 40443369 45341589))) (.spC (.spT (.lf 37527439 37527439) (.lf 40443369 45321841)) (.spT (.lf 37498290 37498290) (.lf 40423631 45282365)))) (.spC (.spC (.spT (.lf 37470497 37470497) (.lf 40423651 45262685)) (.spT (.lf 37444018 37444018) (.lf 40403912 45242947))) (.spC (.spT (.lf 37418814 37418814) (.lf 40403922 45223228)) (.spT (.lf 37394846 37394846) (.lf 40403922 45203499))))) (.spC (.spC (.spC (.spT (.lf 37372078 37372078) (.lf 40403912 45183742)) (.spT (.lf 37350475 37350475) (.lf 40384194 45164023))) (.spC (.spT (.lf 37330001 37330001) (.lf 40384194 45144304)) (.spT (.lf 37310626 37310626) (.lf 40384194 45124585)))) (.spC (.spC (.spT (.lf 37292317 37292317) (.lf 40384194 45104867)) (.spT (.lf 37275043 37275043) (.lf 40384194 45085148))) (.spC (.spT (.lf 37258777 37258777) (.lf 40384194 45085148)) (.spT (.lf 37243489 37243489) (.lf 40384194 45065429)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37229153 37229153) (.lf 40384165 45065573)) (.spT (.lf 37215742 37215742) (.lf 40384165 45045854))) (.spC (.spT (.lf 37203232 37203232) (.lf 40384165 45026135)) (.spT (.lf 37191598 37191598) (.lf 40403884 45026135)))) (.spC (.spC (.spT (.lf 37180816 37180816) (.lf 40403893 45026126)) (.spT (.lf 37170864 37170864) (.lf 40403893 45006397))) (.spC (.spT (.lf 37161720 37161720) (.lf 40423622 45006397)) (.spT (.lf 37153364 37153364) (.lf 40423622 45006397))))) (.spC (.spC (.spC (.spT (.lf 37145774 37145774) (.lf 40423602 45006397)) (.spT (.lf 37138931 37138931) (.lf 40443350 45006397))) (.spC (.spT (.lf 37132816 37132816) (.lf 40443350 44986650)) (.spT (.lf 37127410 37127410) (.lf 40463098 44986650)))) (.spC (.spC (.spT (.lf 37122696 37122696) (.lf 40463098 44986650)) (.spT (.lf 37118657 37118657) (.lf 40482855 44986650))) (.spC (.spT (.lf 37115275 37115275) (.lf 40482855 44986640)) (.spT (.lf 37112535 37112535) (.lf 40502632 45006417))))))) = true) :=
  ⟨c4_B2a_sub_58, c4_B2a_sub_59, c4_B2a_sub_60⟩
