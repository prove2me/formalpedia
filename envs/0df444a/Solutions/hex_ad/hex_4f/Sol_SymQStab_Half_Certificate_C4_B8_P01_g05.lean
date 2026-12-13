-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P01_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:35:59.771599+00:00
-- url     : https://prove2.me/submissions/41e2f611-f4bf-484c-b076-60b17413c99e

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
import Definitions.hex_f8.hex_aa.Def_YuHalf_Cert_Data_C4_B8_Base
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

private theorem c4_B8_sub_51_p0 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 40620296 63090808) (.lf 40620296 63090808)) (.spC (.lf 39522450 61326413) (.lf 39522450 61326413))) (.spC (.spC (.lf 38305790 59842420) (.lf 38305790 59842420)) (.spC (.lf 37274480 58626947) (.lf 37274480 58626947)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_51_p1 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 36547706 57296712) (.lf 36547706 57296712)) (.spC (.lf 36051904 56092621) (.lf 36051904 56092621))) (.spC (.spC (.lf 35703229 55115237) (.lf 35703229 55115237)) (.spC (.lf 35355921 54142776) (.lf 35286867 53935612)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_51_p2 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35042756 53283495) (.lf 34974313 53078166)) (.spC (.lf 34770050 52499465) (.spC (.lf 34736095 52329689) (.lf 34736095 52329689)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_51_p3 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 34601656 51959930) (.lf 34601656 51959930)) (.spC (.lf 34500383 51656111) (.lf 34500383 51656111))) (.spC (.spC (.lf 34432868 51285237) (.lf 34432868 51285237)) (.spC (.lf 34298626 51016754) (.lf 34298626 51016754)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_51_p4 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 34216648 50688336) (.lf 34216648 50638214)) (.spC (.lf 34149883 50421279) (.spT (.lf 29733225 43887937) (.lf 34133209 50354580)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_51_p5 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29704202 43760981) (.lf 34099892 50221312)) (.spT (.lf 29675209 43634149) (.lf 34066607 50088174))) (.spC (.spT (.lf 29646243 43507441) (.lf 34033355 49955166)) (.spT (.lf 29617306 43380856) (.lf 34000136 49822288)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_51_p6 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29588396 43271163) (.lf 33966947 49706308)) (.spT (.lf 29559515 43144826) (.lf 33933793 49573689))) (.spC (.spT (.lf 29530662 43035157) (.lf 33900670 49457745)) (.spT (.lf 29516250 42922476) (.lf 33884126 49341930)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_51_p7 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29487489 42813207) (.lf 33851108 49226405)) (.spT (.lf 29473098 42766774) (.lf 33834587 49110760))) (.spC (.spT (.lf 29429945 42660466) (.lf 33785049 48995162)) (.spT (.lf 29363959 42495500) (.lf 33785049 48896183)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_51 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 40620296 63090808) (.lf 40620296 63090808)) (.spC (.lf 39522450 61326413) (.lf 39522450 61326413))) (.spC (.spC (.lf 38305790 59842420) (.lf 38305790 59842420)) (.spC (.lf 37274480 58626947) (.lf 37274480 58626947)))) (.spC (.spC (.spC (.lf 36547706 57296712) (.lf 36547706 57296712)) (.spC (.lf 36051904 56092621) (.lf 36051904 56092621))) (.spC (.spC (.lf 35703229 55115237) (.lf 35703229 55115237)) (.spC (.lf 35355921 54142776) (.lf 35286867 53935612))))) (.spC (.spC (.spC (.spC (.lf 35042756 53283495) (.lf 34974313 53078166)) (.spC (.lf 34770050 52499465) (.spC (.lf 34736095 52329689) (.lf 34736095 52329689)))) (.spC (.spC (.spC (.lf 34601656 51959930) (.lf 34601656 51959930)) (.spC (.lf 34500383 51656111) (.lf 34500383 51656111))) (.spC (.spC (.lf 34432868 51285237) (.lf 34432868 51285237)) (.spC (.lf 34298626 51016754) (.lf 34298626 51016754))))) (.spC (.spC (.spC (.spC (.lf 34216648 50688336) (.lf 34216648 50638214)) (.spC (.lf 34149883 50421279) (.spT (.lf 29733225 43887937) (.lf 34133209 50354580)))) (.spC (.spC (.spT (.lf 29704202 43760981) (.lf 34099892 50221312)) (.spT (.lf 29675209 43634149) (.lf 34066607 50088174))) (.spC (.spT (.lf 29646243 43507441) (.lf 34033355 49955166)) (.spT (.lf 29617306 43380856) (.lf 34000136 49822288))))) (.spC (.spC (.spC (.spT (.lf 29588396 43271163) (.lf 33966947 49706308)) (.spT (.lf 29559515 43144826) (.lf 33933793 49573689))) (.spC (.spT (.lf 29530662 43035157) (.lf 33900670 49457745)) (.spT (.lf 29516250 42922476) (.lf 33884126 49341930)))) (.spC (.spC (.spT (.lf 29487489 42813207) (.lf 33851108 49226405)) (.spT (.lf 29473098 42766774) (.lf 33834587 49110760))) (.spC (.spT (.lf 29429945 42660466) (.lf 33785049 48995162)) (.spT (.lf 29363959 42495500) (.lf 33785049 48896183)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B8_sub_51_p0 c4_B8_sub_51_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B8_sub_51_p2 c4_B8_sub_51_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) c4_B8_sub_51_p4 c4_B8_sub_51_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) c4_B8_sub_51_p6 c4_B8_sub_51_p7))))

private theorem c4_B8_sub_52_p0 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60001334 93603876) (.lf 69503808 108536334)) (.spT (.lf 59476541 92248490) (.lf 68895903 107050344))) (.spC (.spT (.lf 58779524 91279672) (.lf 68088499 105642090)) (.spT (.lf 57737290 89724053) (.lf 67032863 104256568)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_52_p1 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57093614 89225135) (.lf 66135589 103175610)) (.spT (.lf 56171825 87849991) (.lf 65363578 102403600))) (.spC (.spT (.lf 55630010 87487697) (.lf 64733102 101900927)) (.spT (.lf 54767529 86268463) (.lf 63729488 100458232)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_52_p2 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54351872 85561365) (.lf 63245815 99643441)) (.spT (.lf 54087257 84767761) (.lf 62937900 98781278))) (.spC (.spT (.lf 53823569 83976613) (.lf 62631063 97921811)) (.spT (.lf 53613731 83237410) (.lf 62386887 97128240)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_52_p3 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53406731 82748176) (.lf 62146014 96342617)) (.spT (.lf 53198517 82074322) (.lf 61903729 95615763))) (.spC (.spT (.lf 53042712 81449527) (.lf 61722429 94951308)) (.spT (.lf 52835918 80840424) (.lf 61481795 94289567)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_52_p4 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52713139 80244234) (.lf 61338926 93662124)) (.spT (.lf 52558857 79864138) (.lf 61159397 93003852))) (.spC (.spT (.lf 52218313 79175450) (.lf 61040585 92528078)) (.spT (.lf 52065479 78678565) (.lf 60861929 91992112)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_52_p5 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51989482 78371966) (.lf 60773094 91428685)) (.spT (.lf 51888040 77923116) (.lf 60654512 90954359))) (.spC (.spT (.lf 51575459 77261471) (.lf 60565677 90510212)) (.spT (.lf 51499983 76837696) (.lf 60477044 90067049)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_52_p6 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51897079 76889116) (.lf 60389329 89627490)) (.spT (.lf 51375117 76047255) (.lf 60330412 89244533))) (.spC (.spT (.lf 51324848 75676867) (.lf 60271381 88861231)) (.spT (.lf 51745185 75777932) (.lf 60212579 88479022)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_52_p7 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51694752 75466729) (.lf 60153893 88155440)) (.spT (.lf 51644268 75126656) (.lf 60095149 87802976))) (.spC (.spT (.lf 51174824 74833382) (.lf 60095206 87509715)) (.spT (.lf 51124848 74493641) (.lf 60036519 87157594)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_52 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 60001334 93603876) (.lf 69503808 108536334)) (.spT (.lf 59476541 92248490) (.lf 68895903 107050344))) (.spC (.spT (.lf 58779524 91279672) (.lf 68088499 105642090)) (.spT (.lf 57737290 89724053) (.lf 67032863 104256568)))) (.spC (.spC (.spT (.lf 57093614 89225135) (.lf 66135589 103175610)) (.spT (.lf 56171825 87849991) (.lf 65363578 102403600))) (.spC (.spT (.lf 55630010 87487697) (.lf 64733102 101900927)) (.spT (.lf 54767529 86268463) (.lf 63729488 100458232))))) (.spC (.spC (.spC (.spT (.lf 54351872 85561365) (.lf 63245815 99643441)) (.spT (.lf 54087257 84767761) (.lf 62937900 98781278))) (.spC (.spT (.lf 53823569 83976613) (.lf 62631063 97921811)) (.spT (.lf 53613731 83237410) (.lf 62386887 97128240)))) (.spC (.spC (.spT (.lf 53406731 82748176) (.lf 62146014 96342617)) (.spT (.lf 53198517 82074322) (.lf 61903729 95615763))) (.spC (.spT (.lf 53042712 81449527) (.lf 61722429 94951308)) (.spT (.lf 52835918 80840424) (.lf 61481795 94289567)))))) (.spC (.spC (.spC (.spC (.spT (.lf 52713139 80244234) (.lf 61338926 93662124)) (.spT (.lf 52558857 79864138) (.lf 61159397 93003852))) (.spC (.spT (.lf 52218313 79175450) (.lf 61040585 92528078)) (.spT (.lf 52065479 78678565) (.lf 60861929 91992112)))) (.spC (.spC (.spT (.lf 51989482 78371966) (.lf 60773094 91428685)) (.spT (.lf 51888040 77923116) (.lf 60654512 90954359))) (.spC (.spT (.lf 51575459 77261471) (.lf 60565677 90510212)) (.spT (.lf 51499983 76837696) (.lf 60477044 90067049))))) (.spC (.spC (.spC (.spT (.lf 51897079 76889116) (.lf 60389329 89627490)) (.spT (.lf 51375117 76047255) (.lf 60330412 89244533))) (.spC (.spT (.lf 51324848 75676867) (.lf 60271381 88861231)) (.spT (.lf 51745185 75777932) (.lf 60212579 88479022)))) (.spC (.spC (.spT (.lf 51694752 75466729) (.lf 60153893 88155440)) (.spT (.lf 51644268 75126656) (.lf 60095149 87802976))) (.spC (.spT (.lf 51174824 74833382) (.lf 60095206 87509715)) (.spT (.lf 51124848 74493641) (.lf 60036519 87157594))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B8_sub_52_p0 c4_B8_sub_52_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B8_sub_52_p2 c4_B8_sub_52_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B8_sub_52_p4 c4_B8_sub_52_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B8_sub_52_p6 c4_B8_sub_52_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 40620296 63090808) (.lf 40620296 63090808)) (.spC (.lf 39522450 61326413) (.lf 39522450 61326413))) (.spC (.spC (.lf 38305790 59842420) (.lf 38305790 59842420)) (.spC (.lf 37274480 58626947) (.lf 37274480 58626947)))) (.spC (.spC (.spC (.lf 36547706 57296712) (.lf 36547706 57296712)) (.spC (.lf 36051904 56092621) (.lf 36051904 56092621))) (.spC (.spC (.lf 35703229 55115237) (.lf 35703229 55115237)) (.spC (.lf 35355921 54142776) (.lf 35286867 53935612))))) (.spC (.spC (.spC (.spC (.lf 35042756 53283495) (.lf 34974313 53078166)) (.spC (.lf 34770050 52499465) (.spC (.lf 34736095 52329689) (.lf 34736095 52329689)))) (.spC (.spC (.spC (.lf 34601656 51959930) (.lf 34601656 51959930)) (.spC (.lf 34500383 51656111) (.lf 34500383 51656111))) (.spC (.spC (.lf 34432868 51285237) (.lf 34432868 51285237)) (.spC (.lf 34298626 51016754) (.lf 34298626 51016754))))) (.spC (.spC (.spC (.spC (.lf 34216648 50688336) (.lf 34216648 50638214)) (.spC (.lf 34149883 50421279) (.spT (.lf 29733225 43887937) (.lf 34133209 50354580)))) (.spC (.spC (.spT (.lf 29704202 43760981) (.lf 34099892 50221312)) (.spT (.lf 29675209 43634149) (.lf 34066607 50088174))) (.spC (.spT (.lf 29646243 43507441) (.lf 34033355 49955166)) (.spT (.lf 29617306 43380856) (.lf 34000136 49822288))))) (.spC (.spC (.spC (.spT (.lf 29588396 43271163) (.lf 33966947 49706308)) (.spT (.lf 29559515 43144826) (.lf 33933793 49573689))) (.spC (.spT (.lf 29530662 43035157) (.lf 33900670 49457745)) (.spT (.lf 29516250 42922476) (.lf 33884126 49341930)))) (.spC (.spC (.spT (.lf 29487489 42813207) (.lf 33851108 49226405)) (.spT (.lf 29473098 42766774) (.lf 33834587 49110760))) (.spC (.spT (.lf 29429945 42660466) (.lf 33785049 48995162)) (.spT (.lf 29363959 42495500) (.lf 33785049 48896183)))))))) = true) ∧
    (evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 60001334 93603876) (.lf 69503808 108536334)) (.spT (.lf 59476541 92248490) (.lf 68895903 107050344))) (.spC (.spT (.lf 58779524 91279672) (.lf 68088499 105642090)) (.spT (.lf 57737290 89724053) (.lf 67032863 104256568)))) (.spC (.spC (.spT (.lf 57093614 89225135) (.lf 66135589 103175610)) (.spT (.lf 56171825 87849991) (.lf 65363578 102403600))) (.spC (.spT (.lf 55630010 87487697) (.lf 64733102 101900927)) (.spT (.lf 54767529 86268463) (.lf 63729488 100458232))))) (.spC (.spC (.spC (.spT (.lf 54351872 85561365) (.lf 63245815 99643441)) (.spT (.lf 54087257 84767761) (.lf 62937900 98781278))) (.spC (.spT (.lf 53823569 83976613) (.lf 62631063 97921811)) (.spT (.lf 53613731 83237410) (.lf 62386887 97128240)))) (.spC (.spC (.spT (.lf 53406731 82748176) (.lf 62146014 96342617)) (.spT (.lf 53198517 82074322) (.lf 61903729 95615763))) (.spC (.spT (.lf 53042712 81449527) (.lf 61722429 94951308)) (.spT (.lf 52835918 80840424) (.lf 61481795 94289567)))))) (.spC (.spC (.spC (.spC (.spT (.lf 52713139 80244234) (.lf 61338926 93662124)) (.spT (.lf 52558857 79864138) (.lf 61159397 93003852))) (.spC (.spT (.lf 52218313 79175450) (.lf 61040585 92528078)) (.spT (.lf 52065479 78678565) (.lf 60861929 91992112)))) (.spC (.spC (.spT (.lf 51989482 78371966) (.lf 60773094 91428685)) (.spT (.lf 51888040 77923116) (.lf 60654512 90954359))) (.spC (.spT (.lf 51575459 77261471) (.lf 60565677 90510212)) (.spT (.lf 51499983 76837696) (.lf 60477044 90067049))))) (.spC (.spC (.spC (.spT (.lf 51897079 76889116) (.lf 60389329 89627490)) (.spT (.lf 51375117 76047255) (.lf 60330412 89244533))) (.spC (.spT (.lf 51324848 75676867) (.lf 60271381 88861231)) (.spT (.lf 51745185 75777932) (.lf 60212579 88479022)))) (.spC (.spC (.spT (.lf 51694752 75466729) (.lf 60153893 88155440)) (.spT (.lf 51644268 75126656) (.lf 60095149 87802976))) (.spC (.spT (.lf 51174824 74833382) (.lf 60095206 87509715)) (.spT (.lf 51124848 74493641) (.lf 60036519 87157594))))))) = true) :=
  ⟨c4_B8_sub_51, c4_B8_sub_52⟩
