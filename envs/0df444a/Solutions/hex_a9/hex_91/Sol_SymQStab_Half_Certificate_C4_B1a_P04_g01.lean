-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P04_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:38:21.731473+00:00
-- url     : https://prove2.me/submissions/d13b22a0-36fe-4603-9689-d8f925e99439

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

private theorem c4_B1a_sub_76_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212637519072610799630426308608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15610255 15610255) (.lf 16545755 17459123)) (.spT (.lf 15587715 15587715) (.lf 16521565 17434934))) (.lf 22628405 22628405)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_76_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212637519072610799630426308608, 0, true⟩ ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15565260 15565260) (.lf 16497438 17409786)) (.spT (.lf 15542889 15542889) (.lf 16481343 17393691))) (.lf 22575759 22575759)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_76_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28251949 28251949) (.lf 30185265 31888431)) (.spT (.lf 28193115 28193115) (.lf 30126366 31829533))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_76_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 15520601 15520601) (.lf 16446411 17351854)) (.spT (.lf 15498396 15498396) (.lf 16430358 17335801))) (.spT (.lf 15465243 15465243) (.lf 16398291 17303734))) (.lf 22497557 22497557)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_76_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.lf 28105743 28105743) (.lf 30008857 31725102)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_76_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212734233138179969964402802688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15421326 15421326) (.lf 16353072 17259671)) (.spT (.lf 15377732 15377732) (.lf 16313205 17219805))) (.lf 22394694 22394694)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_76_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212734233138179969964402802688, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15334459 15334459) (.lf 16252219 17151683)) (.spT (.lf 15291501 15291501) (.lf 16220554 17120018))) (.lf 22293406 22293406)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_76_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27990859 27990859) (.lf 29925213 31616730)) (.spT (.lf 27877779 27877779) (.lf 29808545 31500062))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_76_p8 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212811604390635306231583997952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15248857 15248857) (.lf 16180882 17083685)) (.spT (.lf 15206523 15206523) (.lf 16133592 17036395))) (.lf 22193658 22193658)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_76_p9 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212811604390635306231583997952, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15164494 15164494) (.lf 16094092 16995130)) (.spT (.lf 15122769 15122769) (.lf 16039244 16932446))) (.lf 22095417 22095417)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_76_p10 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27766464 27766464) (.lf 29692167 31381108)) (.spT (.lf 27656876 27656876) (.lf 29576464 31265405))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_76_p11 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212888975643090642498765193216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15081343 15081343) (.lf 16013149 16909737)) (.spT (.lf 15040213 15040213) (.lf 15958497 16855084))) (.lf 21998649 21998649)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_76_p12 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212888975643090642498765193216, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14999377 14999377) (.lf 15912110 16801754)) (.spT (.lf 14958831 14958831) (.lf 15881047 16770691))) (.lf 21903324 21903324)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_76_p13 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27548976 27548976) (.lf 29461120 31147411)) (.spT (.lf 27442728 27442728) (.lf 29346374 31032665))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_76 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15610255 15610255) (.lf 16545755 17459123)) (.spT (.lf 15587715 15587715) (.lf 16521565 17434934))) (.lf 22628405 22628405)) (.spT (.spC (.spT (.lf 15565260 15565260) (.lf 16497438 17409786)) (.spT (.lf 15542889 15542889) (.lf 16481343 17393691))) (.lf 22575759 22575759))) (.spC (.spT (.lf 28251949 28251949) (.lf 30185265 31888431)) (.spT (.lf 28193115 28193115) (.lf 30126366 31829533)))) (.spT (.spT (.spC (.spC (.spT (.lf 15520601 15520601) (.lf 16446411 17351854)) (.spT (.lf 15498396 15498396) (.lf 16430358 17335801))) (.spT (.lf 15465243 15465243) (.lf 16398291 17303734))) (.lf 22497557 22497557)) (.spT (.lf 28105743 28105743) (.lf 30008857 31725102)))) (.spT (.spC (.spT (.spC (.spT (.lf 15421326 15421326) (.lf 16353072 17259671)) (.spT (.lf 15377732 15377732) (.lf 16313205 17219805))) (.lf 22394694 22394694)) (.spT (.spC (.spT (.lf 15334459 15334459) (.lf 16252219 17151683)) (.spT (.lf 15291501 15291501) (.lf 16220554 17120018))) (.lf 22293406 22293406))) (.spC (.spT (.lf 27990859 27990859) (.lf 29925213 31616730)) (.spT (.lf 27877779 27877779) (.lf 29808545 31500062))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15248857 15248857) (.lf 16180882 17083685)) (.spT (.lf 15206523 15206523) (.lf 16133592 17036395))) (.lf 22193658 22193658)) (.spT (.spC (.spT (.lf 15164494 15164494) (.lf 16094092 16995130)) (.spT (.lf 15122769 15122769) (.lf 16039244 16932446))) (.lf 22095417 22095417))) (.spC (.spT (.lf 27766464 27766464) (.lf 29692167 31381108)) (.spT (.lf 27656876 27656876) (.lf 29576464 31265405)))) (.spT (.spC (.spT (.spC (.spT (.lf 15081343 15081343) (.lf 16013149 16909737)) (.spT (.lf 15040213 15040213) (.lf 15958497 16855084))) (.lf 21998649 21998649)) (.spT (.spC (.spT (.lf 14999377 14999377) (.lf 15912110 16801754)) (.spT (.lf 14958831 14958831) (.lf 15881047 16770691))) (.lf 21903324 21903324))) (.spC (.spT (.lf 27548976 27548976) (.lf 29461120 31147411)) (.spT (.lf 27442728 27442728) (.lf 29346374 31032665)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212637519072610799630426308608, 0, true⟩) (by decide +kernel) c4_B1a_sub_76_p0 c4_B1a_sub_76_p1) c4_B1a_sub_76_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1a_sub_76_p3 c4_B1a_sub_76_p4)) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212734233138179969964402802688, 0, true⟩) (by decide +kernel) c4_B1a_sub_76_p5 c4_B1a_sub_76_p6) c4_B1a_sub_76_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212811604390635306231583997952, 0, true⟩) (by decide +kernel) c4_B1a_sub_76_p8 c4_B1a_sub_76_p9) c4_B1a_sub_76_p10) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212888975643090642498765193216, 0, true⟩) (by decide +kernel) c4_B1a_sub_76_p11 c4_B1a_sub_76_p12) c4_B1a_sub_76_p13)))

private theorem c4_B1a_sub_77_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423212966346895545978765946388480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14918572 14918572) (.lf 15842419 16731300)) (.spT (.lf 14878596 14878596) (.lf 15803798 16692679))) (.lf 21809409 21809409)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_77_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212966346895545978765946388480, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14838902 14838902) (.lf 15760070 16649560)) (.spT (.lf 14799485 14799485) (.lf 15721687 16611177))) (.lf 21716875 21716875)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_77_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27338097 27338097) (.lf 29217928 30889622)) (.spT (.lf 27235049 27235049) (.lf 29132578 30804273))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_77_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213043718148001315033127583744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14760344 14760344) (.lf 15680901 16565830)) (.spT (.lf 14721475 14721475) (.lf 15642599 16527528))) (.lf 21625694 21625694)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_77_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213043718148001315033127583744, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14682875 14682875) (.lf 15604558 16488954)) (.spT (.lf 14644541 14644541) (.lf 15558819 16443215))) (.lf 21535837 21535837)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_77_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27133549 27133549) (.lf 29018890 30688131)) (.spT (.lf 27033566 27033566) (.lf 28920090 30589331))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_77_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213121089400456651300308779008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14606471 14606471) (.lf 15516023 16393800)) (.spT (.lf 14568662 14568662) (.lf 15485733 16363510))) (.lf 21447275 21447275)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_77_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213121089400456651300308779008, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14531112 14531112) (.lf 15448004 16326469)) (.spT (.lf 14493817 14493817) (.lf 15410307 16288772))) (.lf 21359984 21359984)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_77_p8 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26935069 26935069) (.lf 28829220 30512238)) (.spT (.lf 26838025 26838025) (.lf 28716934 30385917))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_77_p9 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213198460652911987567489974272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14456775 14456775) (.lf 15375054 16253332)) (.spT (.lf 14419983 14419983) (.lf 15337609 16215887))) (.lf 21273936 21273936)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_77_p10 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213198460652911987567489974272, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14383440 14383440) (.lf 15292609 16164115)) (.spT (.lf 14347142 14347142) (.lf 15255328 16126834))) (.lf 21189106 21189106)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_77_p11 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26742406 26742406) (.lf 28618876 30285651)) (.spT (.lf 26648183 26648183) (.lf 28521296 30188071))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_77 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14918572 14918572) (.lf 15842419 16731300)) (.spT (.lf 14878596 14878596) (.lf 15803798 16692679))) (.lf 21809409 21809409)) (.spT (.spC (.spT (.lf 14838902 14838902) (.lf 15760070 16649560)) (.spT (.lf 14799485 14799485) (.lf 15721687 16611177))) (.lf 21716875 21716875))) (.spC (.spT (.lf 27338097 27338097) (.lf 29217928 30889622)) (.spT (.lf 27235049 27235049) (.lf 29132578 30804273)))) (.spT (.spC (.spT (.spC (.spT (.lf 14760344 14760344) (.lf 15680901 16565830)) (.spT (.lf 14721475 14721475) (.lf 15642599 16527528))) (.lf 21625694 21625694)) (.spT (.spC (.spT (.lf 14682875 14682875) (.lf 15604558 16488954)) (.spT (.lf 14644541 14644541) (.lf 15558819 16443215))) (.lf 21535837 21535837))) (.spC (.spT (.lf 27133549 27133549) (.lf 29018890 30688131)) (.spT (.lf 27033566 27033566) (.lf 28920090 30589331))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14606471 14606471) (.lf 15516023 16393800)) (.spT (.lf 14568662 14568662) (.lf 15485733 16363510))) (.lf 21447275 21447275)) (.spT (.spC (.spT (.lf 14531112 14531112) (.lf 15448004 16326469)) (.spT (.lf 14493817 14493817) (.lf 15410307 16288772))) (.lf 21359984 21359984))) (.spC (.spT (.lf 26935069 26935069) (.lf 28829220 30512238)) (.spT (.lf 26838025 26838025) (.lf 28716934 30385917)))) (.spT (.spC (.spT (.spC (.spT (.lf 14456775 14456775) (.lf 15375054 16253332)) (.spT (.lf 14419983 14419983) (.lf 15337609 16215887))) (.lf 21273936 21273936)) (.spT (.spC (.spT (.lf 14383440 14383440) (.lf 15292609 16164115)) (.spT (.lf 14347142 14347142) (.lf 15255328 16126834))) (.lf 21189106 21189106))) (.spC (.spT (.lf 26742406 26742406) (.lf 28618876 30285651)) (.spT (.lf 26648183 26648183) (.lf 28521296 30188071)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212966346895545978765946388480, 0, true⟩) (by decide +kernel) c4_B1a_sub_77_p0 c4_B1a_sub_77_p1) c4_B1a_sub_77_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213043718148001315033127583744, 0, true⟩) (by decide +kernel) c4_B1a_sub_77_p3 c4_B1a_sub_77_p4) c4_B1a_sub_77_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213121089400456651300308779008, 0, true⟩) (by decide +kernel) c4_B1a_sub_77_p6 c4_B1a_sub_77_p7) c4_B1a_sub_77_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213198460652911987567489974272, 0, true⟩) (by decide +kernel) c4_B1a_sub_77_p9 c4_B1a_sub_77_p10) c4_B1a_sub_77_p11)))

private theorem c4_B1a_sub_78_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213275831905367323834671169536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14311087 14311087) (.lf 15209258 16077512)) (.spT (.lf 14275272 14275272) (.lf 15179581 16047835))) (.lf 21105470 21105470)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_78_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213275831905367323834671169536, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14239696 14239696) (.lf 15150078 16018932)) (.spT (.lf 14204355 14204355) (.lf 15120517 15989371))) (.lf 21023004 21023004)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_78_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26555327 26555327) (.lf 28412427 30063205)) (.spT (.lf 26463811 26463811) (.lf 28301765 29952544))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_78_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213353203157822660101852364800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14169248 14169248) (.lf 15085721 15955102)) (.spT (.lf 14134372 14134372) (.lf 15048998 15918379))) (.lf 20941685 20941685)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_78_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213353203157822660101852364800, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14099725 14099725) (.lf 15010230 15879036)) (.spT (.lf 14065304 14065304) (.lf 14958950 15820431))) (.lf 20861489 20861489)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_78_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26373607 26373607) (.lf 28212363 29863131)) (.spT (.lf 26284692 26284692) (.lf 28143519 29808056))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_78_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213430574410277996369033560064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14031107 14031107) (.lf 14944404 15808807)) (.spT (.lf 13997133 13997133) (.lf 14900664 15765068))) (.lf 20782395 20782395)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_78_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213430574410277996369033560064, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13963378 13963378) (.lf 14875724 15740638)) (.spT (.lf 13929842 13929842) (.lf 14832312 15689991))) (.lf 20704382 20704382)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_78_p8 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26197037 26197037) (.lf 28047508 29709792)) (.spT (.lf 26110620 26110620) (.lf 27951783 29614067))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_78_p9 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213507945662733332636214755328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13896521 13896521) (.lf 14810522 15674901)) (.spT (.lf 13863414 13863414) (.lf 14767300 15624476))) (.lf 20627428 20627428)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_78_p10 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213507945662733332636214755328, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13830519 13830519) (.lf 14738388 15596102)) (.spT (.lf 13797833 13797833) (.lf 14688135 15545849))) (.lf 20551512 20551512)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_78_p11 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26025417 26025417) (.lf 27870012 29516478)) (.spT (.lf 25941403 25941403) (.lf 27788521 29434987))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_78 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14311087 14311087) (.lf 15209258 16077512)) (.spT (.lf 14275272 14275272) (.lf 15179581 16047835))) (.lf 21105470 21105470)) (.spT (.spC (.spT (.lf 14239696 14239696) (.lf 15150078 16018932)) (.spT (.lf 14204355 14204355) (.lf 15120517 15989371))) (.lf 21023004 21023004))) (.spC (.spT (.lf 26555327 26555327) (.lf 28412427 30063205)) (.spT (.lf 26463811 26463811) (.lf 28301765 29952544)))) (.spT (.spC (.spT (.spC (.spT (.lf 14169248 14169248) (.lf 15085721 15955102)) (.spT (.lf 14134372 14134372) (.lf 15048998 15918379))) (.lf 20941685 20941685)) (.spT (.spC (.spT (.lf 14099725 14099725) (.lf 15010230 15879036)) (.spT (.lf 14065304 14065304) (.lf 14958950 15820431))) (.lf 20861489 20861489))) (.spC (.spT (.lf 26373607 26373607) (.lf 28212363 29863131)) (.spT (.lf 26284692 26284692) (.lf 28143519 29808056))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14031107 14031107) (.lf 14944404 15808807)) (.spT (.lf 13997133 13997133) (.lf 14900664 15765068))) (.lf 20782395 20782395)) (.spT (.spC (.spT (.lf 13963378 13963378) (.lf 14875724 15740638)) (.spT (.lf 13929842 13929842) (.lf 14832312 15689991))) (.lf 20704382 20704382))) (.spC (.spT (.lf 26197037 26197037) (.lf 28047508 29709792)) (.spT (.lf 26110620 26110620) (.lf 27951783 29614067)))) (.spT (.spC (.spT (.spC (.spT (.lf 13896521 13896521) (.lf 14810522 15674901)) (.spT (.lf 13863414 13863414) (.lf 14767300 15624476))) (.lf 20627428 20627428)) (.spT (.spC (.spT (.lf 13830519 13830519) (.lf 14738388 15596102)) (.spT (.lf 13797833 13797833) (.lf 14688135 15545849))) (.lf 20551512 20551512))) (.spC (.spT (.lf 26025417 26025417) (.lf 27870012 29516478)) (.spT (.lf 25941403 25941403) (.lf 27788521 29434987)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213275831905367323834671169536, 0, true⟩) (by decide +kernel) c4_B1a_sub_78_p0 c4_B1a_sub_78_p1) c4_B1a_sub_78_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213353203157822660101852364800, 0, true⟩) (by decide +kernel) c4_B1a_sub_78_p3 c4_B1a_sub_78_p4) c4_B1a_sub_78_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213430574410277996369033560064, 0, true⟩) (by decide +kernel) c4_B1a_sub_78_p6 c4_B1a_sub_78_p7) c4_B1a_sub_78_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213507945662733332636214755328, 0, true⟩) (by decide +kernel) c4_B1a_sub_78_p9 c4_B1a_sub_78_p10) c4_B1a_sub_78_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15610255 15610255) (.lf 16545755 17459123)) (.spT (.lf 15587715 15587715) (.lf 16521565 17434934))) (.lf 22628405 22628405)) (.spT (.spC (.spT (.lf 15565260 15565260) (.lf 16497438 17409786)) (.spT (.lf 15542889 15542889) (.lf 16481343 17393691))) (.lf 22575759 22575759))) (.spC (.spT (.lf 28251949 28251949) (.lf 30185265 31888431)) (.spT (.lf 28193115 28193115) (.lf 30126366 31829533)))) (.spT (.spT (.spC (.spC (.spT (.lf 15520601 15520601) (.lf 16446411 17351854)) (.spT (.lf 15498396 15498396) (.lf 16430358 17335801))) (.spT (.lf 15465243 15465243) (.lf 16398291 17303734))) (.lf 22497557 22497557)) (.spT (.lf 28105743 28105743) (.lf 30008857 31725102)))) (.spT (.spC (.spT (.spC (.spT (.lf 15421326 15421326) (.lf 16353072 17259671)) (.spT (.lf 15377732 15377732) (.lf 16313205 17219805))) (.lf 22394694 22394694)) (.spT (.spC (.spT (.lf 15334459 15334459) (.lf 16252219 17151683)) (.spT (.lf 15291501 15291501) (.lf 16220554 17120018))) (.lf 22293406 22293406))) (.spC (.spT (.lf 27990859 27990859) (.lf 29925213 31616730)) (.spT (.lf 27877779 27877779) (.lf 29808545 31500062))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15248857 15248857) (.lf 16180882 17083685)) (.spT (.lf 15206523 15206523) (.lf 16133592 17036395))) (.lf 22193658 22193658)) (.spT (.spC (.spT (.lf 15164494 15164494) (.lf 16094092 16995130)) (.spT (.lf 15122769 15122769) (.lf 16039244 16932446))) (.lf 22095417 22095417))) (.spC (.spT (.lf 27766464 27766464) (.lf 29692167 31381108)) (.spT (.lf 27656876 27656876) (.lf 29576464 31265405)))) (.spT (.spC (.spT (.spC (.spT (.lf 15081343 15081343) (.lf 16013149 16909737)) (.spT (.lf 15040213 15040213) (.lf 15958497 16855084))) (.lf 21998649 21998649)) (.spT (.spC (.spT (.lf 14999377 14999377) (.lf 15912110 16801754)) (.spT (.lf 14958831 14958831) (.lf 15881047 16770691))) (.lf 21903324 21903324))) (.spC (.spT (.lf 27548976 27548976) (.lf 29461120 31147411)) (.spT (.lf 27442728 27442728) (.lf 29346374 31032665)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14918572 14918572) (.lf 15842419 16731300)) (.spT (.lf 14878596 14878596) (.lf 15803798 16692679))) (.lf 21809409 21809409)) (.spT (.spC (.spT (.lf 14838902 14838902) (.lf 15760070 16649560)) (.spT (.lf 14799485 14799485) (.lf 15721687 16611177))) (.lf 21716875 21716875))) (.spC (.spT (.lf 27338097 27338097) (.lf 29217928 30889622)) (.spT (.lf 27235049 27235049) (.lf 29132578 30804273)))) (.spT (.spC (.spT (.spC (.spT (.lf 14760344 14760344) (.lf 15680901 16565830)) (.spT (.lf 14721475 14721475) (.lf 15642599 16527528))) (.lf 21625694 21625694)) (.spT (.spC (.spT (.lf 14682875 14682875) (.lf 15604558 16488954)) (.spT (.lf 14644541 14644541) (.lf 15558819 16443215))) (.lf 21535837 21535837))) (.spC (.spT (.lf 27133549 27133549) (.lf 29018890 30688131)) (.spT (.lf 27033566 27033566) (.lf 28920090 30589331))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14606471 14606471) (.lf 15516023 16393800)) (.spT (.lf 14568662 14568662) (.lf 15485733 16363510))) (.lf 21447275 21447275)) (.spT (.spC (.spT (.lf 14531112 14531112) (.lf 15448004 16326469)) (.spT (.lf 14493817 14493817) (.lf 15410307 16288772))) (.lf 21359984 21359984))) (.spC (.spT (.lf 26935069 26935069) (.lf 28829220 30512238)) (.spT (.lf 26838025 26838025) (.lf 28716934 30385917)))) (.spT (.spC (.spT (.spC (.spT (.lf 14456775 14456775) (.lf 15375054 16253332)) (.spT (.lf 14419983 14419983) (.lf 15337609 16215887))) (.lf 21273936 21273936)) (.spT (.spC (.spT (.lf 14383440 14383440) (.lf 15292609 16164115)) (.spT (.lf 14347142 14347142) (.lf 15255328 16126834))) (.lf 21189106 21189106))) (.spC (.spT (.lf 26742406 26742406) (.lf 28618876 30285651)) (.spT (.lf 26648183 26648183) (.lf 28521296 30188071)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14311087 14311087) (.lf 15209258 16077512)) (.spT (.lf 14275272 14275272) (.lf 15179581 16047835))) (.lf 21105470 21105470)) (.spT (.spC (.spT (.lf 14239696 14239696) (.lf 15150078 16018932)) (.spT (.lf 14204355 14204355) (.lf 15120517 15989371))) (.lf 21023004 21023004))) (.spC (.spT (.lf 26555327 26555327) (.lf 28412427 30063205)) (.spT (.lf 26463811 26463811) (.lf 28301765 29952544)))) (.spT (.spC (.spT (.spC (.spT (.lf 14169248 14169248) (.lf 15085721 15955102)) (.spT (.lf 14134372 14134372) (.lf 15048998 15918379))) (.lf 20941685 20941685)) (.spT (.spC (.spT (.lf 14099725 14099725) (.lf 15010230 15879036)) (.spT (.lf 14065304 14065304) (.lf 14958950 15820431))) (.lf 20861489 20861489))) (.spC (.spT (.lf 26373607 26373607) (.lf 28212363 29863131)) (.spT (.lf 26284692 26284692) (.lf 28143519 29808056))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14031107 14031107) (.lf 14944404 15808807)) (.spT (.lf 13997133 13997133) (.lf 14900664 15765068))) (.lf 20782395 20782395)) (.spT (.spC (.spT (.lf 13963378 13963378) (.lf 14875724 15740638)) (.spT (.lf 13929842 13929842) (.lf 14832312 15689991))) (.lf 20704382 20704382))) (.spC (.spT (.lf 26197037 26197037) (.lf 28047508 29709792)) (.spT (.lf 26110620 26110620) (.lf 27951783 29614067)))) (.spT (.spC (.spT (.spC (.spT (.lf 13896521 13896521) (.lf 14810522 15674901)) (.spT (.lf 13863414 13863414) (.lf 14767300 15624476))) (.lf 20627428 20627428)) (.spT (.spC (.spT (.lf 13830519 13830519) (.lf 14738388 15596102)) (.spT (.lf 13797833 13797833) (.lf 14688135 15545849))) (.lf 20551512 20551512))) (.spC (.spT (.lf 26025417 26025417) (.lf 27870012 29516478)) (.spT (.lf 25941403 25941403) (.lf 27788521 29434987)))))) = true) :=
  ⟨c4_B1a_sub_76, c4_B1a_sub_77, c4_B1a_sub_78⟩
