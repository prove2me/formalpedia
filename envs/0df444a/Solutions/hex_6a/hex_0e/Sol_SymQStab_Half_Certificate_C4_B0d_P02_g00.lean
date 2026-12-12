-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P02_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:42:36.238962+00:00
-- url     : https://prove2.me/submissions/13132a2c-226f-44d2-bc7d-ea4309d3c391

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_40_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209610368820295768176962043904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10760719 10760719) (.lf 11666196 12232686)) (.spT (.lf 10740714 10740714) (.lf 11643388 12209878))) (.lf 16689026 16689026)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_40_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209610368820295768176962043904, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10720807 10720807) (.lf 11620647 12186355)) (.spT (.lf 10700998 10700998) (.lf 11603591 12169299))) (.lf 16653557 16653557)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_40_p2 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21439683 21439683) (.lf 23208326 24396516)) (.spT (.lf 21407690 21407690) (.lf 23185684 24373874))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_40_p3 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209629711633409602243757342720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10681284 10681284) (.lf 11584832 12143700)) (.spT (.lf 10661665 10661665) (.lf 11562139 12132354))) (.lf 16618464 16618464)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_40_p4 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209629711633409602243757342720, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10642142 10642142) (.lf 11550925 12110145)) (.spT (.lf 10622713 10622713) (.lf 11539612 12087518))) (.lf 16583743 16583743)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_40_p5 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21376066 21376066) (.lf 23154051 24343621)) (.spT (.lf 21344805 21344805) (.lf 23131451 24309721))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_40_p6 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209649054446523436310552641536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10603376 10603376) (.lf 11511961 12072371)) (.spT (.lf 10584133 10584133) (.lf 11495114 12049909))) (.lf 16549387 16549387)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_40_p7 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209649054446523436310552641536, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10564982 10564982) (.lf 11478294 12032256)) (.spT (.lf 10545922 10545922) (.lf 11461489 12015450))) (.lf 16515391 16515391)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_40_p8 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21313902 21313902) (.lf 23099857 24277269)) (.spT (.lf 21283351 21283351) (.lf 23077299 24254710))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_40_p9 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209668397259637270377347940352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10526953 10526953) (.lf 11439125 11991958)) (.spT (.lf 10508074 10508074) (.lf 11422360 11975193))) (.lf 16481750 16481750)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_40_p10 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209668397259637270377347940352, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10489284 10489284) (.lf 11402041 11959544)) (.spT (.lf 10470583 10470583) (.lf 11385387 11937339))) (.lf 16448459 16448459)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_40_p11 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21253148 21253148) (.lf 23045674 24222347)) (.spT (.lf 21223287 21223287) (.lf 23023157 24188572))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_40 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10760719 10760719) (.lf 11666196 12232686)) (.spT (.lf 10740714 10740714) (.lf 11643388 12209878))) (.lf 16689026 16689026)) (.spT (.spC (.spT (.lf 10720807 10720807) (.lf 11620647 12186355)) (.spT (.lf 10700998 10700998) (.lf 11603591 12169299))) (.lf 16653557 16653557))) (.spC (.spT (.lf 21439683 21439683) (.lf 23208326 24396516)) (.spT (.lf 21407690 21407690) (.lf 23185684 24373874)))) (.spT (.spC (.spT (.spC (.spT (.lf 10681284 10681284) (.lf 11584832 12143700)) (.spT (.lf 10661665 10661665) (.lf 11562139 12132354))) (.lf 16618464 16618464)) (.spT (.spC (.spT (.lf 10642142 10642142) (.lf 11550925 12110145)) (.spT (.lf 10622713 10622713) (.lf 11539612 12087518))) (.lf 16583743 16583743))) (.spC (.spT (.lf 21376066 21376066) (.lf 23154051 24343621)) (.spT (.lf 21344805 21344805) (.lf 23131451 24309721))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10603376 10603376) (.lf 11511961 12072371)) (.spT (.lf 10584133 10584133) (.lf 11495114 12049909))) (.lf 16549387 16549387)) (.spT (.spC (.spT (.lf 10564982 10564982) (.lf 11478294 12032256)) (.spT (.lf 10545922 10545922) (.lf 11461489 12015450))) (.lf 16515391 16515391))) (.spC (.spT (.lf 21313902 21313902) (.lf 23099857 24277269)) (.spT (.lf 21283351 21283351) (.lf 23077299 24254710)))) (.spT (.spC (.spT (.spC (.spT (.lf 10526953 10526953) (.lf 11439125 11991958)) (.spT (.lf 10508074 10508074) (.lf 11422360 11975193))) (.lf 16481750 16481750)) (.spT (.spC (.spT (.lf 10489284 10489284) (.lf 11402041 11959544)) (.spT (.lf 10470583 10470583) (.lf 11385387 11937339))) (.lf 16448459 16448459))) (.spC (.spT (.lf 21253148 21253148) (.lf 23045674 24222347)) (.spT (.lf 21223287 21223287) (.lf 23023157 24188572)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209610368820295768176962043904, 0, true⟩) (by decide +kernel) c4_B0d_sub_40_p0 c4_B0d_sub_40_p1) c4_B0d_sub_40_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209629711633409602243757342720, 0, true⟩) (by decide +kernel) c4_B0d_sub_40_p3 c4_B0d_sub_40_p4) c4_B0d_sub_40_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209649054446523436310552641536, 0, true⟩) (by decide +kernel) c4_B0d_sub_40_p6 c4_B0d_sub_40_p7) c4_B0d_sub_40_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209668397259637270377347940352, 0, true⟩) (by decide +kernel) c4_B0d_sub_40_p9 c4_B0d_sub_40_p10) c4_B0d_sub_40_p11)))

private theorem c4_B0d_sub_41_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209687740072751104444143239168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10451971 10451971) (.lf 11367269 11921329)) (.spT (.lf 10433446 10433446) (.lf 11350666 11899192))) (.lf 16415512 16415512)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_41_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209687740072751104444143239168, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10415007 10415007) (.lf 11328502 11876174)) (.spT (.lf 10396656 10396656) (.lf 11317461 11859611))) (.lf 16382905 16382905)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_41_p2 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21193764 21193764) (.lf 23001778 24159174)) (.spT (.lf 21164573 21164573) (.lf 22968117 24136733))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_41_p3 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209707082885864938510938537984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10378389 10378389) (.lf 11300901 11843789)) (.spT (.lf 10360208 10360208) (.lf 11284379 11827267))) (.lf 16350634 16350634)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_41_p4 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209707082885864938510938537984, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10342112 10342112) (.lf 11267790 11805484)) (.spT (.lf 10324099 10324099) (.lf 11251309 11789003))) (.lf 16318692 16318692)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_41_p5 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21135710 21135710) (.lf 22938634 24099767)) (.spT (.lf 21107169 21107169) (.lf 22916189 24077323))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_41_p6 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209726425698978772577733836800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10306170 10306170) (.lf 11236213 11770451)) (.spT (.lf 10288323 10288323) (.lf 11214289 11748526))) (.lf 16287076 16287076)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_41_p7 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209726425698978772577733836800, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10270559 10270559) (.lf 11197920 11735619)) (.spT (.lf 10252876 10252876) (.lf 11181509 11713738))) (.lf 16255781 16255781)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_41_p8 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21078947 21078947) (.lf 22893902 24051885)) (.spT (.lf 21051039 21051039) (.lf 22860350 24029517))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_41_p9 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209745768512092606644529135616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10235275 10235275) (.lf 11165151 11701246)) (.spT (.lf 10217753 10217753) (.lf 11143323 11679418))) (.lf 16224802 16224802)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_41_p10 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209745768512092606644529135616, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10200312 10200312) (.lf 11128739 11658590)) (.spT (.lf 10182950 10182950) (.lf 11117903 11647753))) (.lf 16194135 16194135)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_41_p11 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21023441 21023441) (.lf 22838080 23993584)) (.spT (.lf 20996147 20996147) (.lf 22815777 23971281))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_41 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10451971 10451971) (.lf 11367269 11921329)) (.spT (.lf 10433446 10433446) (.lf 11350666 11899192))) (.lf 16415512 16415512)) (.spT (.spC (.spT (.lf 10415007 10415007) (.lf 11328502 11876174)) (.spT (.lf 10396656 10396656) (.lf 11317461 11859611))) (.lf 16382905 16382905))) (.spC (.spT (.lf 21193764 21193764) (.lf 23001778 24159174)) (.spT (.lf 21164573 21164573) (.lf 22968117 24136733)))) (.spT (.spC (.spT (.spC (.spT (.lf 10378389 10378389) (.lf 11300901 11843789)) (.spT (.lf 10360208 10360208) (.lf 11284379 11827267))) (.lf 16350634 16350634)) (.spT (.spC (.spT (.lf 10342112 10342112) (.lf 11267790 11805484)) (.spT (.lf 10324099 10324099) (.lf 11251309 11789003))) (.lf 16318692 16318692))) (.spC (.spT (.lf 21135710 21135710) (.lf 22938634 24099767)) (.spT (.lf 21107169 21107169) (.lf 22916189 24077323))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10306170 10306170) (.lf 11236213 11770451)) (.spT (.lf 10288323 10288323) (.lf 11214289 11748526))) (.lf 16287076 16287076)) (.spT (.spC (.spT (.lf 10270559 10270559) (.lf 11197920 11735619)) (.spT (.lf 10252876 10252876) (.lf 11181509 11713738))) (.lf 16255781 16255781))) (.spC (.spT (.lf 21078947 21078947) (.lf 22893902 24051885)) (.spT (.lf 21051039 21051039) (.lf 22860350 24029517)))) (.spT (.spC (.spT (.spC (.spT (.lf 10235275 10235275) (.lf 11165151 11701246)) (.spT (.lf 10217753 10217753) (.lf 11143323 11679418))) (.lf 16224802 16224802)) (.spT (.spC (.spT (.lf 10200312 10200312) (.lf 11128739 11658590)) (.spT (.lf 10182950 10182950) (.lf 11117903 11647753))) (.lf 16194135 16194135))) (.spC (.spT (.lf 21023441 21023441) (.lf 22838080 23993584)) (.spT (.lf 20996147 20996147) (.lf 22815777 23971281)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209687740072751104444143239168, 0, true⟩) (by decide +kernel) c4_B0d_sub_41_p0 c4_B0d_sub_41_p1) c4_B0d_sub_41_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209707082885864938510938537984, 0, true⟩) (by decide +kernel) c4_B0d_sub_41_p3 c4_B0d_sub_41_p4) c4_B0d_sub_41_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209726425698978772577733836800, 0, true⟩) (by decide +kernel) c4_B0d_sub_41_p6 c4_B0d_sub_41_p7) c4_B0d_sub_41_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209745768512092606644529135616, 0, true⟩) (by decide +kernel) c4_B0d_sub_41_p9 c4_B0d_sub_41_p10) c4_B0d_sub_41_p11)))

private theorem c4_B0d_sub_42_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209765111325206440711324434432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10165667 10165667) (.lf 11099923 11629907)) (.spT (.lf 10148463 10148463) (.lf 11078201 11608185))) (.lf 16163777 16163777)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_42_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209765111325206440711324434432, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10131336 10131336) (.lf 11067403 11596494)) (.spT (.lf 10114286 10114286) (.lf 11045724 11580234))) (.lf 16133721 16133721)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_42_p2 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20969154 20969154) (.lf 22793504 23941072)) (.spT (.lf 20942457 20942457) (.lf 22771278 23918845))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_42_p3 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209784454138320274778119733248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10097313 10097313) (.lf 11036763 11562708)) (.spT (.lf 10080416 10080416) (.lf 11020619 11541184))) (.lf 16103965 16103965)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_42_p4 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209784454138320274778119733248, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10063595 10063595) (.lf 11004423 11525234)) (.spT (.lf 10046849 10046849) (.lf 10988311 11509122))) (.lf 16074504 16074504)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_42_p5 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20916053 20916053) (.lf 22748997 23887129)) (.spT (.lf 20889938 20889938) (.lf 22726824 23864957))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_42_p6 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209803796951434108844915032064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10030178 10030178) (.lf 10972275 11490751)) (.spT (.lf 10013581 10013581) (.lf 10950845 11474679))) (.lf 16045335 16045335)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_42_p7 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209803796951434108844915032064, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9997057 9997057) (.lf 10940036 11457447)) (.spT (.lf 9980607 9980607) (.lf 10924010 11441422))) (.lf 16016453 16016453)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_42_p8 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20864107 20864107) (.lf 22693484 23832989)) (.spT (.lf 20838556 20838556) (.lf 22671387 23810893))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_42_p9 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209823139764547942911710330880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9964230 9964230) (.lf 10908829 11429181)) (.spT (.lf 9947925 9947925) (.lf 10892865 11407896))) (.lf 15987854 15987854)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_42_p10 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209823139764547942911710330880, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9931691 9931691) (.lf 10876796 11394278)) (.spT (.lf 9915529 9915529) (.lf 10866175 11378345))) (.lf 15959534 15959534)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_42_p11 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20813282 20813282) (.lf 22660177 23799051)) (.spT (.lf 20788281 20788281) (.lf 22638134 23754965))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_42 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10165667 10165667) (.lf 11099923 11629907)) (.spT (.lf 10148463 10148463) (.lf 11078201 11608185))) (.lf 16163777 16163777)) (.spT (.spC (.spT (.lf 10131336 10131336) (.lf 11067403 11596494)) (.spT (.lf 10114286 10114286) (.lf 11045724 11580234))) (.lf 16133721 16133721))) (.spC (.spT (.lf 20969154 20969154) (.lf 22793504 23941072)) (.spT (.lf 20942457 20942457) (.lf 22771278 23918845)))) (.spT (.spC (.spT (.spC (.spT (.lf 10097313 10097313) (.lf 11036763 11562708)) (.spT (.lf 10080416 10080416) (.lf 11020619 11541184))) (.lf 16103965 16103965)) (.spT (.spC (.spT (.lf 10063595 10063595) (.lf 11004423 11525234)) (.spT (.lf 10046849 10046849) (.lf 10988311 11509122))) (.lf 16074504 16074504))) (.spC (.spT (.lf 20916053 20916053) (.lf 22748997 23887129)) (.spT (.lf 20889938 20889938) (.lf 22726824 23864957))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10030178 10030178) (.lf 10972275 11490751)) (.spT (.lf 10013581 10013581) (.lf 10950845 11474679))) (.lf 16045335 16045335)) (.spT (.spC (.spT (.lf 9997057 9997057) (.lf 10940036 11457447)) (.spT (.lf 9980607 9980607) (.lf 10924010 11441422))) (.lf 16016453 16016453))) (.spC (.spT (.lf 20864107 20864107) (.lf 22693484 23832989)) (.spT (.lf 20838556 20838556) (.lf 22671387 23810893)))) (.spT (.spC (.spT (.spC (.spT (.lf 9964230 9964230) (.lf 10908829 11429181)) (.spT (.lf 9947925 9947925) (.lf 10892865 11407896))) (.lf 15987854 15987854)) (.spT (.spC (.spT (.lf 9931691 9931691) (.lf 10876796 11394278)) (.spT (.lf 9915529 9915529) (.lf 10866175 11378345))) (.lf 15959534 15959534))) (.spC (.spT (.lf 20813282 20813282) (.lf 22660177 23799051)) (.spT (.lf 20788281 20788281) (.lf 22638134 23754965)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209765111325206440711324434432, 0, true⟩) (by decide +kernel) c4_B0d_sub_42_p0 c4_B0d_sub_42_p1) c4_B0d_sub_42_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209784454138320274778119733248, 0, true⟩) (by decide +kernel) c4_B0d_sub_42_p3 c4_B0d_sub_42_p4) c4_B0d_sub_42_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209803796951434108844915032064, 0, true⟩) (by decide +kernel) c4_B0d_sub_42_p6 c4_B0d_sub_42_p7) c4_B0d_sub_42_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209823139764547942911710330880, 0, true⟩) (by decide +kernel) c4_B0d_sub_42_p9 c4_B0d_sub_42_p10) c4_B0d_sub_42_p11)))

private theorem c4_B0d_sub_43_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9899437 9899437) (.lf 10848105 11361841)) (.spT (.lf 9883416 9883416) (.lf 10832206 11345942))) (.lf 15931491 15931491)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_43_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9867465 9867465) (.lf 10816478 11330558)) (.spT (.lf 9851583 9851583) (.lf 10805910 11314706))) (.lf 15903720 15903720)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_43_p2 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20763549 20763549) (.lf 22611559 23738099)) (.spT (.lf 20739083 20739083) (.lf 22589521 23716060))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_43_p3 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9835770 9835770) (.lf 10790770 11295571)) (.spT (.lf 9820026 9820026) (.lf 10774979 11279780))) (.lf 15876217 15876217)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_43_p4 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9804349 9804349) (.lf 10759239 11264339)) (.spT (.lf 9788741 9788741) (.lf 10743486 11248586))) (.lf 15848979 15848979)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_43_p5 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20714879 20714879) (.lf 22567439 23687046)) (.spT (.lf 20690933 20690933) (.lf 22545443 23665050))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_43_p6 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9773199 9773199) (.lf 10728342 11233771)) (.spT (.lf 9757725 9757725) (.lf 10717885 11223314))) (.lf 15822003 15822003)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_43_p7 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9742316 9742316) (.lf 10702190 11205531)) (.spT (.lf 9726974 9726974) (.lf 10686536 11189877))) (.lf 15795285 15795285)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_43_p8 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20667243 20667243) (.lf 22527053 23644075)) (.spT (.lf 20643804 20643804) (.lf 22505054 23622076))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_43_p9 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9711696 9711696) (.lf 10670908 11167252)) (.spT (.lf 9696484 9696484) (.lf 10655292 11156842))) (.lf 15768822 15768822)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_43_p10 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9681337 9681337) (.lf 10645369 11140261)) (.spT (.lf 9666254 9666254) (.lf 10629821 11124712))) (.lf 15742611 15742611)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_43_p11 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20620614 20620614) (.lf 22483119 23601158)) (.spT (.lf 20597669 20597669) (.lf 22461185 23579223))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_43 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9899437 9899437) (.lf 10848105 11361841)) (.spT (.lf 9883416 9883416) (.lf 10832206 11345942))) (.lf 15931491 15931491)) (.spT (.spC (.spT (.lf 9867465 9867465) (.lf 10816478 11330558)) (.spT (.lf 9851583 9851583) (.lf 10805910 11314706))) (.lf 15903720 15903720))) (.spC (.spT (.lf 20763549 20763549) (.lf 22611559 23738099)) (.spT (.lf 20739083 20739083) (.lf 22589521 23716060)))) (.spT (.spC (.spT (.spC (.spT (.lf 9835770 9835770) (.lf 10790770 11295571)) (.spT (.lf 9820026 9820026) (.lf 10774979 11279780))) (.lf 15876217 15876217)) (.spT (.spC (.spT (.lf 9804349 9804349) (.lf 10759239 11264339)) (.spT (.lf 9788741 9788741) (.lf 10743486 11248586))) (.lf 15848979 15848979))) (.spC (.spT (.lf 20714879 20714879) (.lf 22567439 23687046)) (.spT (.lf 20690933 20690933) (.lf 22545443 23665050))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9773199 9773199) (.lf 10728342 11233771)) (.spT (.lf 9757725 9757725) (.lf 10717885 11223314))) (.lf 15822003 15822003)) (.spT (.spC (.spT (.lf 9742316 9742316) (.lf 10702190 11205531)) (.spT (.lf 9726974 9726974) (.lf 10686536 11189877))) (.lf 15795285 15795285))) (.spC (.spT (.lf 20667243 20667243) (.lf 22527053 23644075)) (.spT (.lf 20643804 20643804) (.lf 22505054 23622076)))) (.spT (.spC (.spT (.spC (.spT (.lf 9711696 9711696) (.lf 10670908 11167252)) (.spT (.lf 9696484 9696484) (.lf 10655292 11156842))) (.lf 15768822 15768822)) (.spT (.spC (.spT (.lf 9681337 9681337) (.lf 10645369 11140261)) (.spT (.lf 9666254 9666254) (.lf 10629821 11124712))) (.lf 15742611 15742611))) (.spC (.spT (.lf 20620614 20620614) (.lf 22483119 23601158)) (.spT (.lf 20597669 20597669) (.lf 22461185 23579223)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩) (by decide +kernel) c4_B0d_sub_43_p0 c4_B0d_sub_43_p1) c4_B0d_sub_43_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩) (by decide +kernel) c4_B0d_sub_43_p3 c4_B0d_sub_43_p4) c4_B0d_sub_43_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩) (by decide +kernel) c4_B0d_sub_43_p6 c4_B0d_sub_43_p7) c4_B0d_sub_43_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩) (by decide +kernel) c4_B0d_sub_43_p9 c4_B0d_sub_43_p10) c4_B0d_sub_43_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10760719 10760719) (.lf 11666196 12232686)) (.spT (.lf 10740714 10740714) (.lf 11643388 12209878))) (.lf 16689026 16689026)) (.spT (.spC (.spT (.lf 10720807 10720807) (.lf 11620647 12186355)) (.spT (.lf 10700998 10700998) (.lf 11603591 12169299))) (.lf 16653557 16653557))) (.spC (.spT (.lf 21439683 21439683) (.lf 23208326 24396516)) (.spT (.lf 21407690 21407690) (.lf 23185684 24373874)))) (.spT (.spC (.spT (.spC (.spT (.lf 10681284 10681284) (.lf 11584832 12143700)) (.spT (.lf 10661665 10661665) (.lf 11562139 12132354))) (.lf 16618464 16618464)) (.spT (.spC (.spT (.lf 10642142 10642142) (.lf 11550925 12110145)) (.spT (.lf 10622713 10622713) (.lf 11539612 12087518))) (.lf 16583743 16583743))) (.spC (.spT (.lf 21376066 21376066) (.lf 23154051 24343621)) (.spT (.lf 21344805 21344805) (.lf 23131451 24309721))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10603376 10603376) (.lf 11511961 12072371)) (.spT (.lf 10584133 10584133) (.lf 11495114 12049909))) (.lf 16549387 16549387)) (.spT (.spC (.spT (.lf 10564982 10564982) (.lf 11478294 12032256)) (.spT (.lf 10545922 10545922) (.lf 11461489 12015450))) (.lf 16515391 16515391))) (.spC (.spT (.lf 21313902 21313902) (.lf 23099857 24277269)) (.spT (.lf 21283351 21283351) (.lf 23077299 24254710)))) (.spT (.spC (.spT (.spC (.spT (.lf 10526953 10526953) (.lf 11439125 11991958)) (.spT (.lf 10508074 10508074) (.lf 11422360 11975193))) (.lf 16481750 16481750)) (.spT (.spC (.spT (.lf 10489284 10489284) (.lf 11402041 11959544)) (.spT (.lf 10470583 10470583) (.lf 11385387 11937339))) (.lf 16448459 16448459))) (.spC (.spT (.lf 21253148 21253148) (.lf 23045674 24222347)) (.spT (.lf 21223287 21223287) (.lf 23023157 24188572)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10451971 10451971) (.lf 11367269 11921329)) (.spT (.lf 10433446 10433446) (.lf 11350666 11899192))) (.lf 16415512 16415512)) (.spT (.spC (.spT (.lf 10415007 10415007) (.lf 11328502 11876174)) (.spT (.lf 10396656 10396656) (.lf 11317461 11859611))) (.lf 16382905 16382905))) (.spC (.spT (.lf 21193764 21193764) (.lf 23001778 24159174)) (.spT (.lf 21164573 21164573) (.lf 22968117 24136733)))) (.spT (.spC (.spT (.spC (.spT (.lf 10378389 10378389) (.lf 11300901 11843789)) (.spT (.lf 10360208 10360208) (.lf 11284379 11827267))) (.lf 16350634 16350634)) (.spT (.spC (.spT (.lf 10342112 10342112) (.lf 11267790 11805484)) (.spT (.lf 10324099 10324099) (.lf 11251309 11789003))) (.lf 16318692 16318692))) (.spC (.spT (.lf 21135710 21135710) (.lf 22938634 24099767)) (.spT (.lf 21107169 21107169) (.lf 22916189 24077323))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10306170 10306170) (.lf 11236213 11770451)) (.spT (.lf 10288323 10288323) (.lf 11214289 11748526))) (.lf 16287076 16287076)) (.spT (.spC (.spT (.lf 10270559 10270559) (.lf 11197920 11735619)) (.spT (.lf 10252876 10252876) (.lf 11181509 11713738))) (.lf 16255781 16255781))) (.spC (.spT (.lf 21078947 21078947) (.lf 22893902 24051885)) (.spT (.lf 21051039 21051039) (.lf 22860350 24029517)))) (.spT (.spC (.spT (.spC (.spT (.lf 10235275 10235275) (.lf 11165151 11701246)) (.spT (.lf 10217753 10217753) (.lf 11143323 11679418))) (.lf 16224802 16224802)) (.spT (.spC (.spT (.lf 10200312 10200312) (.lf 11128739 11658590)) (.spT (.lf 10182950 10182950) (.lf 11117903 11647753))) (.lf 16194135 16194135))) (.spC (.spT (.lf 21023441 21023441) (.lf 22838080 23993584)) (.spT (.lf 20996147 20996147) (.lf 22815777 23971281)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10165667 10165667) (.lf 11099923 11629907)) (.spT (.lf 10148463 10148463) (.lf 11078201 11608185))) (.lf 16163777 16163777)) (.spT (.spC (.spT (.lf 10131336 10131336) (.lf 11067403 11596494)) (.spT (.lf 10114286 10114286) (.lf 11045724 11580234))) (.lf 16133721 16133721))) (.spC (.spT (.lf 20969154 20969154) (.lf 22793504 23941072)) (.spT (.lf 20942457 20942457) (.lf 22771278 23918845)))) (.spT (.spC (.spT (.spC (.spT (.lf 10097313 10097313) (.lf 11036763 11562708)) (.spT (.lf 10080416 10080416) (.lf 11020619 11541184))) (.lf 16103965 16103965)) (.spT (.spC (.spT (.lf 10063595 10063595) (.lf 11004423 11525234)) (.spT (.lf 10046849 10046849) (.lf 10988311 11509122))) (.lf 16074504 16074504))) (.spC (.spT (.lf 20916053 20916053) (.lf 22748997 23887129)) (.spT (.lf 20889938 20889938) (.lf 22726824 23864957))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10030178 10030178) (.lf 10972275 11490751)) (.spT (.lf 10013581 10013581) (.lf 10950845 11474679))) (.lf 16045335 16045335)) (.spT (.spC (.spT (.lf 9997057 9997057) (.lf 10940036 11457447)) (.spT (.lf 9980607 9980607) (.lf 10924010 11441422))) (.lf 16016453 16016453))) (.spC (.spT (.lf 20864107 20864107) (.lf 22693484 23832989)) (.spT (.lf 20838556 20838556) (.lf 22671387 23810893)))) (.spT (.spC (.spT (.spC (.spT (.lf 9964230 9964230) (.lf 10908829 11429181)) (.spT (.lf 9947925 9947925) (.lf 10892865 11407896))) (.lf 15987854 15987854)) (.spT (.spC (.spT (.lf 9931691 9931691) (.lf 10876796 11394278)) (.spT (.lf 9915529 9915529) (.lf 10866175 11378345))) (.lf 15959534 15959534))) (.spC (.spT (.lf 20813282 20813282) (.lf 22660177 23799051)) (.spT (.lf 20788281 20788281) (.lf 22638134 23754965)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9899437 9899437) (.lf 10848105 11361841)) (.spT (.lf 9883416 9883416) (.lf 10832206 11345942))) (.lf 15931491 15931491)) (.spT (.spC (.spT (.lf 9867465 9867465) (.lf 10816478 11330558)) (.spT (.lf 9851583 9851583) (.lf 10805910 11314706))) (.lf 15903720 15903720))) (.spC (.spT (.lf 20763549 20763549) (.lf 22611559 23738099)) (.spT (.lf 20739083 20739083) (.lf 22589521 23716060)))) (.spT (.spC (.spT (.spC (.spT (.lf 9835770 9835770) (.lf 10790770 11295571)) (.spT (.lf 9820026 9820026) (.lf 10774979 11279780))) (.lf 15876217 15876217)) (.spT (.spC (.spT (.lf 9804349 9804349) (.lf 10759239 11264339)) (.spT (.lf 9788741 9788741) (.lf 10743486 11248586))) (.lf 15848979 15848979))) (.spC (.spT (.lf 20714879 20714879) (.lf 22567439 23687046)) (.spT (.lf 20690933 20690933) (.lf 22545443 23665050))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9773199 9773199) (.lf 10728342 11233771)) (.spT (.lf 9757725 9757725) (.lf 10717885 11223314))) (.lf 15822003 15822003)) (.spT (.spC (.spT (.lf 9742316 9742316) (.lf 10702190 11205531)) (.spT (.lf 9726974 9726974) (.lf 10686536 11189877))) (.lf 15795285 15795285))) (.spC (.spT (.lf 20667243 20667243) (.lf 22527053 23644075)) (.spT (.lf 20643804 20643804) (.lf 22505054 23622076)))) (.spT (.spC (.spT (.spC (.spT (.lf 9711696 9711696) (.lf 10670908 11167252)) (.spT (.lf 9696484 9696484) (.lf 10655292 11156842))) (.lf 15768822 15768822)) (.spT (.spC (.spT (.lf 9681337 9681337) (.lf 10645369 11140261)) (.spT (.lf 9666254 9666254) (.lf 10629821 11124712))) (.lf 15742611 15742611))) (.spC (.spT (.lf 20620614 20620614) (.lf 22483119 23601158)) (.spT (.lf 20597669 20597669) (.lf 22461185 23579223)))))) = true) :=
  ⟨c4_B0d_sub_40, c4_B0d_sub_41, c4_B0d_sub_42, c4_B0d_sub_43⟩
