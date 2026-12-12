-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P04_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:38:22.110919+00:00
-- url     : https://prove2.me/submissions/da918c4d-9911-4869-9b39-941d0288c902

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_70_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103317049 103317049) (.lf 108612006 117939954)) (.spT (.lf 103416201 103416201) (.lf 108717969 118045917))) (.lf 153094125 153094125)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_70_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103528872 103528872) (.lf 108931063 118177717)) (.spT (.lf 103653729 103653729) (.lf 109090708 118284147))) (.lf 153813968 153813968)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_70_p2 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103789593 103789593) (.lf 109248718 118412841)) (.spT (.lf 103935420 103935420) (.lf 109516222 118626844))) (.lf 154567645 154567645)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_70_p3 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104090282 104090282) (.lf 109783726 118864663)) (.spT (.lf 104253353 104253353) (.lf 109944857 118972084))) (.lf 155347870 155347870)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_70_p4 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104423893 104423893) (.lf 110215166 119201214)) (.spT (.lf 104601243 104601243) (.lf 110431274 119417322))) (.lf 156148972 156148972)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_70_p5 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104784809 104784809) (.lf 110645796 119557974)) (.spT (.lf 104974057 104974057) (.lf 110917253 119775140))) (.lf 156966498 156966498)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_70_p6 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105168506 105168506) (.lf 111132357 120044941)) (.spT (.lf 105367721 105367721) (.lf 111459859 120263276))) (.lf 157796918 157796918)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_70_p7 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105571309 105571309) (.lf 111710572 120503908)) (.spT (.lf 105778914 105778914) (.lf 111928970 120722306))) (.lf 158637417 158637417)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_70_p8 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105990211 105990211) (.lf 112190921 121005229)) (.spT (.lf 106204907 106204907) (.lf 112520571 121224996))) (.lf 159485735 159485735)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_70_p9 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106422732 106422732) (.lf 112739800 121434078)) (.spT (.lf 106643443 106643443) (.lf 113015853 121710130))) (.lf 160340051 160340051)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_70_p10 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106866815 106866815) (.lf 113291267 121975350)) (.spT (.lf 107092644 107092644) (.lf 113568670 122197272))) (.lf 161198889 161198889)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_70_p11 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107320743 107320743) (.lf 113902152 122453452)) (.spT (.lf 107550940 107550940) (.lf 114125271 122732351))) (.lf 162061049 162061049)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_70_p12 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107783077 107783077) (.lf 114477634 123007626)) (.spT (.lf 108017010 108017010) (.lf 114701441 123231434))) (.lf 162925555 162925555)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_70_p13 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108252604 108252604) (.lf 115038249 123557873)) (.spT (.lf 108489739 108489739) (.lf 115263153 123782777))) (.lf 163791609 163791609)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_70_p14 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108728299 108728299) (.lf 115560234 124032081)) (.spT (.lf 108968181 108968181) (.lf 115898790 124314211))) (.lf 164658562 164658562)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_70_p15 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109209289 109209289) (.lf 116125820 124543625)) (.spT (.lf 109451534 109451534) (.lf 116409607 124827413))) (.lf 165525882 165525882)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_70 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 103317049 103317049) (.lf 108612006 117939954)) (.spT (.lf 103416201 103416201) (.lf 108717969 118045917))) (.lf 153094125 153094125)) (.spT (.spC (.spT (.lf 103528872 103528872) (.lf 108931063 118177717)) (.spT (.lf 103653729 103653729) (.lf 109090708 118284147))) (.lf 153813968 153813968))) (.spC (.spT (.spC (.spT (.lf 103789593 103789593) (.lf 109248718 118412841)) (.spT (.lf 103935420 103935420) (.lf 109516222 118626844))) (.lf 154567645 154567645)) (.spT (.spC (.spT (.lf 104090282 104090282) (.lf 109783726 118864663)) (.spT (.lf 104253353 104253353) (.lf 109944857 118972084))) (.lf 155347870 155347870)))) (.spC (.spC (.spT (.spC (.spT (.lf 104423893 104423893) (.lf 110215166 119201214)) (.spT (.lf 104601243 104601243) (.lf 110431274 119417322))) (.lf 156148972 156148972)) (.spT (.spC (.spT (.lf 104784809 104784809) (.lf 110645796 119557974)) (.spT (.lf 104974057 104974057) (.lf 110917253 119775140))) (.lf 156966498 156966498))) (.spC (.spT (.spC (.spT (.lf 105168506 105168506) (.lf 111132357 120044941)) (.spT (.lf 105367721 105367721) (.lf 111459859 120263276))) (.lf 157796918 157796918)) (.spT (.spC (.spT (.lf 105571309 105571309) (.lf 111710572 120503908)) (.spT (.lf 105778914 105778914) (.lf 111928970 120722306))) (.lf 158637417 158637417))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 105990211 105990211) (.lf 112190921 121005229)) (.spT (.lf 106204907 106204907) (.lf 112520571 121224996))) (.lf 159485735 159485735)) (.spT (.spC (.spT (.lf 106422732 106422732) (.lf 112739800 121434078)) (.spT (.lf 106643443 106643443) (.lf 113015853 121710130))) (.lf 160340051 160340051))) (.spC (.spT (.spC (.spT (.lf 106866815 106866815) (.lf 113291267 121975350)) (.spT (.lf 107092644 107092644) (.lf 113568670 122197272))) (.lf 161198889 161198889)) (.spT (.spC (.spT (.lf 107320743 107320743) (.lf 113902152 122453452)) (.spT (.lf 107550940 107550940) (.lf 114125271 122732351))) (.lf 162061049 162061049)))) (.spC (.spC (.spT (.spC (.spT (.lf 107783077 107783077) (.lf 114477634 123007626)) (.spT (.lf 108017010 108017010) (.lf 114701441 123231434))) (.lf 162925555 162925555)) (.spT (.spC (.spT (.lf 108252604 108252604) (.lf 115038249 123557873)) (.spT (.lf 108489739 108489739) (.lf 115263153 123782777))) (.lf 163791609 163791609))) (.spC (.spT (.spC (.spT (.lf 108728299 108728299) (.lf 115560234 124032081)) (.spT (.lf 108968181 108968181) (.lf 115898790 124314211))) (.lf 164658562 164658562)) (.spT (.spC (.spT (.lf 109209289 109209289) (.lf 116125820 124543625)) (.spT (.lf 109451534 109451534) (.lf 116409607 124827413))) (.lf 165525882 165525882)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B1a_sub_70_p0 c4_B1a_sub_70_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B1a_sub_70_p2 c4_B1a_sub_70_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) c4_B1a_sub_70_p4 c4_B1a_sub_70_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) c4_B1a_sub_70_p6 c4_B1a_sub_70_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) c4_B1a_sub_70_p8 c4_B1a_sub_70_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) c4_B1a_sub_70_p10 c4_B1a_sub_70_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) c4_B1a_sub_70_p12 c4_B1a_sub_70_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) c4_B1a_sub_70_p14 c4_B1a_sub_70_p15))))

private theorem c4_B1a_sub_71_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 192877549 192877549) (.lf 202035461 223729996)) (.spT (.lf 193993259 193993259) (.lf 203417912 225112448))) (.spC (.lf 276197784 310458734) (.lf 276197784 310458734))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_71_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 195132703 195132703) (.lf 204814929 226302945)) (.spT (.lf 196289494 196289494) (.lf 206117568 227505381))) (.spC (.lf 280271498 314511273) (.lf 280271498 314511273))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_71_p2 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 197458746 197458746) (.lf 207435889 228718435)) (.spT (.lf 198636693 198636693) (.lf 208858075 230140621))) (.spC (.lf 285099248 319309384) (.lf 285099248 319309384))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_71_p3 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 199820418 199820418) (.lf 210083084 231444281)) (.spT (.lf 201007646 201007646) (.lf 211526245 232681277))) (.lf 289304252 323371379)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_71_p4 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 202196602 202196602) (.lf 212980375 234014792)) (.spT (.lf 203385899 203385899) (.lf 214338934 235373352))) (.lf 293294095 327209672)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_71_p5 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 204574453 204574453) (.lf 215700163 236658661)) (.spT (.lf 205761417 205761417) (.lf 217076072 237928730))) (.lf 297039501 331043652)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_71_p6 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 206946137 206946137) (.lf 218244716 239125954)) (.spT (.lf 208128107 208128107) (.lf 219852609 240626654))) (.lf 300838820 334932573)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_71_p7 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 209306946 209306946) (.lf 221251598 241926967)) (.spT (.lf 210482367 210482367) (.lf 222445792 243121162))) (.lf 304684351 338741127)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_71 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 192877549 192877549) (.lf 202035461 223729996)) (.spT (.lf 193993259 193993259) (.lf 203417912 225112448))) (.spC (.lf 276197784 310458734) (.lf 276197784 310458734))) (.spT (.spC (.spT (.lf 195132703 195132703) (.lf 204814929 226302945)) (.spT (.lf 196289494 196289494) (.lf 206117568 227505381))) (.spC (.lf 280271498 314511273) (.lf 280271498 314511273)))) (.spC (.spT (.spC (.spT (.lf 197458746 197458746) (.lf 207435889 228718435)) (.spT (.lf 198636693 198636693) (.lf 208858075 230140621))) (.spC (.lf 285099248 319309384) (.lf 285099248 319309384))) (.spT (.spC (.spT (.lf 199820418 199820418) (.lf 210083084 231444281)) (.spT (.lf 201007646 201007646) (.lf 211526245 232681277))) (.lf 289304252 323371379)))) (.spC (.spC (.spT (.spC (.spT (.lf 202196602 202196602) (.lf 212980375 234014792)) (.spT (.lf 203385899 203385899) (.lf 214338934 235373352))) (.lf 293294095 327209672)) (.spT (.spC (.spT (.lf 204574453 204574453) (.lf 215700163 236658661)) (.spT (.lf 205761417 205761417) (.lf 217076072 237928730))) (.lf 297039501 331043652))) (.spC (.spT (.spC (.spT (.lf 206946137 206946137) (.lf 218244716 239125954)) (.spT (.lf 208128107 208128107) (.lf 219852609 240626654))) (.lf 300838820 334932573)) (.spT (.spC (.spT (.lf 209306946 209306946) (.lf 221251598 241926967)) (.spT (.lf 210482367 210482367) (.lf 222445792 243121162))) (.lf 304684351 338741127))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) c4_B1a_sub_71_p0 c4_B1a_sub_71_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) c4_B1a_sub_71_p2 c4_B1a_sub_71_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) c4_B1a_sub_71_p4 c4_B1a_sub_71_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B1a_sub_71_p6 c4_B1a_sub_71_p7)))

private theorem c4_B1a_sub_72_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 348925892 399286644) (.lf 385021674 443654376)) (.spT (.lf 354758479 404602372) (.lf 391457632 449711747))) (.spC (.lf 529459136 628993117) (.lf 529459136 628993117))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_72_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 360537179 410285007) (.lf 397834129 456129174)) (.spT (.lf 365425674 415436587) (.lf 404099233 462002709))) (.spC (.lf 547616532 647432396) (.lf 547616532 647432396))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_72_p2 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 370662130 420633276) (.lf 409889872 467866680)) (.spT (.lf 376946890 426598125) (.lf 415941396 473716486))) (.spC (.lf 566123778 664466490) (.lf 566123778 664466490))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_72_p3 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 382139028 431739612) (.lf 421670651 479506990)) (.spT (.lf 387404723 436684307) (.lf 427481074 485109898))) (.spC (.lf 582394927 681342310) (.lf 582394927 681342310))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_72 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 348925892 399286644) (.lf 385021674 443654376)) (.spT (.lf 354758479 404602372) (.lf 391457632 449711747))) (.spC (.lf 529459136 628993117) (.lf 529459136 628993117))) (.spT (.spC (.spT (.lf 360537179 410285007) (.lf 397834129 456129174)) (.spT (.lf 365425674 415436587) (.lf 404099233 462002709))) (.spC (.lf 547616532 647432396) (.lf 547616532 647432396)))) (.spC (.spT (.spC (.spT (.lf 370662130 420633276) (.lf 409889872 467866680)) (.spT (.lf 376946890 426598125) (.lf 415941396 473716486))) (.spC (.lf 566123778 664466490) (.lf 566123778 664466490))) (.spT (.spC (.spT (.lf 382139028 431739612) (.lf 421670651 479506990)) (.spT (.lf 387404723 436684307) (.lf 427481074 485109898))) (.spC (.lf 582394927 681342310) (.lf 582394927 681342310))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B1a_sub_72_p0 c4_B1a_sub_72_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B1a_sub_72_p2 c4_B1a_sub_72_p3))

private theorem c4_B1a_sub_73_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 668469813 819573422) (.lf 668469813 819573422)) (.lf 736035579 915890578)) (.spT (.lf 692593489 843823101) (.lf 760961086 941915741))) (.spC (.spT (.lf 932449218 1218081988) (.lf 994612499 1319097320)) (.lf 1012408747 1336893567))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_73_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 714863182 865412322) (.lf 785429076 966659039)) (.spT (.lf 732232781 885057162) (.lf 807980999 989210963))) (.spC (.lf 1062022528 1389211066) (.lf 1078880028 1409229348))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_73 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 668469813 819573422) (.lf 668469813 819573422)) (.lf 736035579 915890578)) (.spT (.lf 692593489 843823101) (.lf 760961086 941915741))) (.spC (.spT (.lf 932449218 1218081988) (.lf 994612499 1319097320)) (.lf 1012408747 1336893567))) (.spT (.spC (.spT (.lf 714863182 865412322) (.lf 785429076 966659039)) (.spT (.lf 732232781 885057162) (.lf 807980999 989210963))) (.spC (.lf 1062022528 1389211066) (.lf 1078880028 1409229348)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B1a_sub_73_p0 c4_B1a_sub_73_p1)

private theorem c4_B1a_sub_74_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.spC (.lf 1261201555 1770911118) (.lf 1261201555 1770911118)) (.spC (.lf 1498350566 2239819389) (.lf 1498350566 2239819389))) (.spT (.spC (.lf 1338755280 1860059326) (.lf 1338755280 1860059326)) (.lf 1590487042 2329195791))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_74_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.lf 1717285584 2742316492) (.lf 1827963033 3013654754)) (.spT (.lf 1819239758 2837241196) (.lf 2045701139 3395845935))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_74 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1261201555 1770911118) (.lf 1261201555 1770911118)) (.spC (.lf 1498350566 2239819389) (.lf 1498350566 2239819389))) (.spT (.spC (.lf 1338755280 1860059326) (.lf 1338755280 1860059326)) (.lf 1590487042 2329195791))) (.spC (.spT (.lf 1717285584 2742316492) (.lf 1827963033 3013654754)) (.spT (.lf 1819239758 2837241196) (.lf 2045701139 3395845935)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B1a_sub_74_p0 c4_B1a_sub_74_p1)

theorem c4_B1a_bot_s1_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 103317049 103317049) (.lf 108612006 117939954)) (.spT (.lf 103416201 103416201) (.lf 108717969 118045917))) (.lf 153094125 153094125)) (.spT (.spC (.spT (.lf 103528872 103528872) (.lf 108931063 118177717)) (.spT (.lf 103653729 103653729) (.lf 109090708 118284147))) (.lf 153813968 153813968))) (.spC (.spT (.spC (.spT (.lf 103789593 103789593) (.lf 109248718 118412841)) (.spT (.lf 103935420 103935420) (.lf 109516222 118626844))) (.lf 154567645 154567645)) (.spT (.spC (.spT (.lf 104090282 104090282) (.lf 109783726 118864663)) (.spT (.lf 104253353 104253353) (.lf 109944857 118972084))) (.lf 155347870 155347870)))) (.spC (.spC (.spT (.spC (.spT (.lf 104423893 104423893) (.lf 110215166 119201214)) (.spT (.lf 104601243 104601243) (.lf 110431274 119417322))) (.lf 156148972 156148972)) (.spT (.spC (.spT (.lf 104784809 104784809) (.lf 110645796 119557974)) (.spT (.lf 104974057 104974057) (.lf 110917253 119775140))) (.lf 156966498 156966498))) (.spC (.spT (.spC (.spT (.lf 105168506 105168506) (.lf 111132357 120044941)) (.spT (.lf 105367721 105367721) (.lf 111459859 120263276))) (.lf 157796918 157796918)) (.spT (.spC (.spT (.lf 105571309 105571309) (.lf 111710572 120503908)) (.spT (.lf 105778914 105778914) (.lf 111928970 120722306))) (.lf 158637417 158637417))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 105990211 105990211) (.lf 112190921 121005229)) (.spT (.lf 106204907 106204907) (.lf 112520571 121224996))) (.lf 159485735 159485735)) (.spT (.spC (.spT (.lf 106422732 106422732) (.lf 112739800 121434078)) (.spT (.lf 106643443 106643443) (.lf 113015853 121710130))) (.lf 160340051 160340051))) (.spC (.spT (.spC (.spT (.lf 106866815 106866815) (.lf 113291267 121975350)) (.spT (.lf 107092644 107092644) (.lf 113568670 122197272))) (.lf 161198889 161198889)) (.spT (.spC (.spT (.lf 107320743 107320743) (.lf 113902152 122453452)) (.spT (.lf 107550940 107550940) (.lf 114125271 122732351))) (.lf 162061049 162061049)))) (.spC (.spC (.spT (.spC (.spT (.lf 107783077 107783077) (.lf 114477634 123007626)) (.spT (.lf 108017010 108017010) (.lf 114701441 123231434))) (.lf 162925555 162925555)) (.spT (.spC (.spT (.lf 108252604 108252604) (.lf 115038249 123557873)) (.spT (.lf 108489739 108489739) (.lf 115263153 123782777))) (.lf 163791609 163791609))) (.spC (.spT (.spC (.spT (.lf 108728299 108728299) (.lf 115560234 124032081)) (.spT (.lf 108968181 108968181) (.lf 115898790 124314211))) (.lf 164658562 164658562)) (.spT (.spC (.spT (.lf 109209289 109209289) (.lf 116125820 124543625)) (.spT (.lf 109451534 109451534) (.lf 116409607 124827413))) (.lf 165525882 165525882)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 192877549 192877549) (.lf 202035461 223729996)) (.spT (.lf 193993259 193993259) (.lf 203417912 225112448))) (.spC (.lf 276197784 310458734) (.lf 276197784 310458734))) (.spT (.spC (.spT (.lf 195132703 195132703) (.lf 204814929 226302945)) (.spT (.lf 196289494 196289494) (.lf 206117568 227505381))) (.spC (.lf 280271498 314511273) (.lf 280271498 314511273)))) (.spC (.spT (.spC (.spT (.lf 197458746 197458746) (.lf 207435889 228718435)) (.spT (.lf 198636693 198636693) (.lf 208858075 230140621))) (.spC (.lf 285099248 319309384) (.lf 285099248 319309384))) (.spT (.spC (.spT (.lf 199820418 199820418) (.lf 210083084 231444281)) (.spT (.lf 201007646 201007646) (.lf 211526245 232681277))) (.lf 289304252 323371379)))) (.spC (.spC (.spT (.spC (.spT (.lf 202196602 202196602) (.lf 212980375 234014792)) (.spT (.lf 203385899 203385899) (.lf 214338934 235373352))) (.lf 293294095 327209672)) (.spT (.spC (.spT (.lf 204574453 204574453) (.lf 215700163 236658661)) (.spT (.lf 205761417 205761417) (.lf 217076072 237928730))) (.lf 297039501 331043652))) (.spC (.spT (.spC (.spT (.lf 206946137 206946137) (.lf 218244716 239125954)) (.spT (.lf 208128107 208128107) (.lf 219852609 240626654))) (.lf 300838820 334932573)) (.spT (.spC (.spT (.lf 209306946 209306946) (.lf 221251598 241926967)) (.spT (.lf 210482367 210482367) (.lf 222445792 243121162))) (.lf 304684351 338741127))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 348925892 399286644) (.lf 385021674 443654376)) (.spT (.lf 354758479 404602372) (.lf 391457632 449711747))) (.spC (.lf 529459136 628993117) (.lf 529459136 628993117))) (.spT (.spC (.spT (.lf 360537179 410285007) (.lf 397834129 456129174)) (.spT (.lf 365425674 415436587) (.lf 404099233 462002709))) (.spC (.lf 547616532 647432396) (.lf 547616532 647432396)))) (.spC (.spT (.spC (.spT (.lf 370662130 420633276) (.lf 409889872 467866680)) (.spT (.lf 376946890 426598125) (.lf 415941396 473716486))) (.spC (.lf 566123778 664466490) (.lf 566123778 664466490))) (.spT (.spC (.spT (.lf 382139028 431739612) (.lf 421670651 479506990)) (.spT (.lf 387404723 436684307) (.lf 427481074 485109898))) (.spC (.lf 582394927 681342310) (.lf 582394927 681342310))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 668469813 819573422) (.lf 668469813 819573422)) (.lf 736035579 915890578)) (.spT (.lf 692593489 843823101) (.lf 760961086 941915741))) (.spC (.spT (.lf 932449218 1218081988) (.lf 994612499 1319097320)) (.lf 1012408747 1336893567))) (.spT (.spC (.spT (.lf 714863182 865412322) (.lf 785429076 966659039)) (.spT (.lf 732232781 885057162) (.lf 807980999 989210963))) (.spC (.lf 1062022528 1389211066) (.lf 1078880028 1409229348)))) = true) ∧
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1261201555 1770911118) (.lf 1261201555 1770911118)) (.spC (.lf 1498350566 2239819389) (.lf 1498350566 2239819389))) (.spT (.spC (.lf 1338755280 1860059326) (.lf 1338755280 1860059326)) (.lf 1590487042 2329195791))) (.spC (.spT (.lf 1717285584 2742316492) (.lf 1827963033 3013654754)) (.spT (.lf 1819239758 2837241196) (.lf 2045701139 3395845935)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B1a_sub_70, c4_B1a_sub_71, c4_B1a_sub_72, c4_B1a_sub_73, c4_B1a_sub_74, c4_B1a_bot_s1_0⟩
