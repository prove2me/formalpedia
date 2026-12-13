-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P01_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:46:54.22056+00:00
-- url     : https://prove2.me/submissions/7ad2efd0-37ed-4b36-8014-d1c89288de5c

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
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

private theorem c4_B13_sub_49_p0 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 35685835 64642953) (.lf 35685835 64642953)) (.spC (.lf 34994249 62775671) (.lf 34994249 62775671))) (.spC (.spC (.lf 34446810 61044586) (.lf 34446810 61044586)) (.spC (.lf 33718127 59554099) (.lf 33718127 59554099)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_49_p1 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 33278918 58202396) (.lf 33278918 58202396)) (.spC (.lf 32891954 56977010) (.lf 32891954 56977010))) (.spC (.spC (.lf 32571733 55856301) (.lf 32571733 55856301)) (.spC (.lf 32318257 54874079) (.lf 32318257 54874079)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_49_p2 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 32094354 53950023) (.lf 32094354 53950023)) (.spC (.lf 31844593 53075858) (.lf 31844593 53075858))) (.spC (.spC (.lf 31658727 52331665) (.lf 31658727 52331665)) (.spC (.lf 31535301 51652823) (.lf 31535301 51652823)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_49_p3 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 31353140 50983493) (.lf 31353140 50983493)) (.spC (.lf 31261465 50433438) (.lf 31261465 50433438))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_49_p4 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 31169938 49884217) (.lf 31169938 49884217)) (.spC (.lf 31109118 49397662) (.spC (.lf 31078738 49276142) (.lf 31078738 49276142)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_49 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 35685835 64642953) (.lf 35685835 64642953)) (.spC (.lf 34994249 62775671) (.lf 34994249 62775671))) (.spC (.spC (.lf 34446810 61044586) (.lf 34446810 61044586)) (.spC (.lf 33718127 59554099) (.lf 33718127 59554099)))) (.spC (.spC (.spC (.lf 33278918 58202396) (.lf 33278918 58202396)) (.spC (.lf 32891954 56977010) (.lf 32891954 56977010))) (.spC (.spC (.lf 32571733 55856301) (.lf 32571733 55856301)) (.spC (.lf 32318257 54874079) (.lf 32318257 54874079))))) (.spC (.spC (.spC (.spC (.lf 32094354 53950023) (.lf 32094354 53950023)) (.spC (.lf 31844593 53075858) (.lf 31844593 53075858))) (.spC (.spC (.lf 31658727 52331665) (.lf 31658727 52331665)) (.spC (.lf 31535301 51652823) (.lf 31535301 51652823)))) (.spC (.spC (.spC (.lf 31353140 50983493) (.lf 31353140 50983493)) (.spC (.lf 31261465 50433438) (.lf 31261465 50433438))) (.spC (.spC (.lf 31169938 49884217) (.lf 31169938 49884217)) (.spC (.lf 31109118 49397662) (.spC (.lf 31078738 49276142) (.lf 31078738 49276142))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B13_sub_49_p0 c4_B13_sub_49_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B13_sub_49_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B13_sub_49_p3 c4_B13_sub_49_p4)))

private theorem c4_B13_sub_50_p0 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 60777930 110550431) (.lf 60777930 110550431)) (.spC (.lf 59953423 107605764) (.lf 59953423 107605764))) (.spC (.spC (.lf 59128916 105045776) (.lf 59128916 105045776)) (.spC (.lf 58103559 102767205) (.lf 58103559 102767205)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_50_p1 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 57506861 100772358) (.lf 57394543 100323085)) (.spC (.lf 57003396 98926320) (.spT (.lf 48939454 84744621) (.lf 56947729 98536649)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_50_p2 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 56671814 97321428) (.spT (.lf 48607219 83235625) (.lf 56561127 96934023))) (.spC (.spT (.lf 48465184 82504397) (.lf 56395850 96162767)) (.spT (.lf 48323473 81829766) (.lf 56230950 95448199)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_50_p3 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 48205138 81237098) (.lf 56093251 94822183)) (.spT (.lf 48111079 80606904) (.lf 55983801 94165481))) (.spC (.spT (.lf 48017204 80032451) (.lf 55874564 93564572)) (.spT (.lf 47923512 79459225) (.lf 55765541 92964942)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_50_p4 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 47830184 79160096) (.lf 55656941 92422101)) (.spT (.lf 47736765 78588121) (.lf 55548236 91824224))) (.spC (.spT (.lf 47473555 78167395) (.lf 55494201 91390623)) (.spT (.lf 47427194 77692566) (.lf 55440008 90902881)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_50_p5 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 47381825 77251613) (.lf 55386973 90449290)) (.spT (.lf 47358689 77041596) (.lf 55359929 90016579))) (.spC (.spT (.lf 47119454 76615818) (.lf 55332937 89584475)) (.spT (.lf 47073439 76223213) (.lf 55278901 89179205)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_50_p6 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 47073439 75845540) (.lf 55278901 88801532)) (.spT (.lf 47050454 75473983) (.lf 55251909 88423649))) (.spC (.spT (.lf 47027514 75129958) (.lf 55224970 88073311)) (.spT (.lf 47027514 74779409) (.lf 55224970 87722761)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_50 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 60777930 110550431) (.lf 60777930 110550431)) (.spC (.lf 59953423 107605764) (.lf 59953423 107605764))) (.spC (.spC (.lf 59128916 105045776) (.lf 59128916 105045776)) (.spC (.lf 58103559 102767205) (.lf 58103559 102767205)))) (.spC (.spC (.spC (.lf 57506861 100772358) (.lf 57394543 100323085)) (.spC (.lf 57003396 98926320) (.spT (.lf 48939454 84744621) (.lf 56947729 98536649)))) (.spC (.spC (.lf 56671814 97321428) (.spT (.lf 48607219 83235625) (.lf 56561127 96934023))) (.spC (.spT (.lf 48465184 82504397) (.lf 56395850 96162767)) (.spT (.lf 48323473 81829766) (.lf 56230950 95448199)))))) (.spC (.spC (.spC (.spC (.spT (.lf 48205138 81237098) (.lf 56093251 94822183)) (.spT (.lf 48111079 80606904) (.lf 55983801 94165481))) (.spC (.spT (.lf 48017204 80032451) (.lf 55874564 93564572)) (.spT (.lf 47923512 79459225) (.lf 55765541 92964942)))) (.spC (.spC (.spT (.lf 47830184 79160096) (.lf 55656941 92422101)) (.spT (.lf 47736765 78588121) (.lf 55548236 91824224))) (.spC (.spT (.lf 47473555 78167395) (.lf 55494201 91390623)) (.spT (.lf 47427194 77692566) (.lf 55440008 90902881))))) (.spC (.spC (.spC (.spT (.lf 47381825 77251613) (.lf 55386973 90449290)) (.spT (.lf 47358689 77041596) (.lf 55359929 90016579))) (.spC (.spT (.lf 47119454 76615818) (.lf 55332937 89584475)) (.spT (.lf 47073439 76223213) (.lf 55278901 89179205)))) (.spC (.spC (.spT (.lf 47073439 75845540) (.lf 55278901 88801532)) (.spT (.lf 47050454 75473983) (.lf 55251909 88423649))) (.spC (.spT (.lf 47027514 75129958) (.lf 55224970 88073311)) (.spT (.lf 47027514 74779409) (.lf 55224970 87722761))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B13_sub_50_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B13_sub_50_p1 c4_B13_sub_50_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B13_sub_50_p3 c4_B13_sub_50_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B13_sub_50_p5 c4_B13_sub_50_p6)))

private theorem c4_B13_sub_51_p0 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 94318150 171752957) (.lf 110758929 202471253)) (.spT (.lf 93219298 167591936) (.lf 109468533 197524738))) (.spC (.spT (.lf 91456766 163631985) (.lf 108393204 193270752)) (.spT (.lf 90699857 160380385) (.lf 106509924 189504192)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_51_p1 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 89943697 158011109) (.lf 105621956 186066941)) (.spT (.lf 89418223 155192510) (.lf 105004885 183084432))) (.spC (.spT (.lf 88575546 152571591) (.lf 104494654 180327983)) (.spT (.lf 88230222 150642074) (.lf 104087267 177883664)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_51_p2 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 87544860 148852689) (.lf 103756871 175602507)) (.spT (.lf 87288881 147009481) (.lf 103453488 173681084))) (.spC (.spT (.lf 87161265 145232713) (.lf 103302241 171865322)) (.spT (.lf 87479319 144048529) (.lf 103201409 170252012)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_51_p3 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 87033775 142551715) (.lf 103151140 168742434)) (.spT (.lf 87033775 141192476) (.lf 103151140 167383195))) (.spC (.spT (.lf 87320516 140360513) (.lf 103251972 166173506)) (.spT (.lf 87320516 139352193) (.lf 103251972 164963522)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_51 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 94318150 171752957) (.lf 110758929 202471253)) (.spT (.lf 93219298 167591936) (.lf 109468533 197524738))) (.spC (.spT (.lf 91456766 163631985) (.lf 108393204 193270752)) (.spT (.lf 90699857 160380385) (.lf 106509924 189504192)))) (.spC (.spC (.spT (.lf 89943697 158011109) (.lf 105621956 186066941)) (.spT (.lf 89418223 155192510) (.lf 105004885 183084432))) (.spC (.spT (.lf 88575546 152571591) (.lf 104494654 180327983)) (.spT (.lf 88230222 150642074) (.lf 104087267 177883664))))) (.spC (.spC (.spC (.spT (.lf 87544860 148852689) (.lf 103756871 175602507)) (.spT (.lf 87288881 147009481) (.lf 103453488 173681084))) (.spC (.spT (.lf 87161265 145232713) (.lf 103302241 171865322)) (.spT (.lf 87479319 144048529) (.lf 103201409 170252012)))) (.spC (.spC (.spT (.lf 87033775 142551715) (.lf 103151140 168742434)) (.spT (.lf 87033775 141192476) (.lf 103151140 167383195))) (.spC (.spT (.lf 87320516 140360513) (.lf 103251972 166173506)) (.spT (.lf 87320516 139352193) (.lf 103251972 164963522)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B13_sub_51_p0 c4_B13_sub_51_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B13_sub_51_p2 c4_B13_sub_51_p3))

private theorem c4_B13_sub_52_p0 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 175923647 321766390) (.lf 208502101 382850990)) (.spT (.lf 172187817 308557337) (.lf 204074450 366750442))) (.spC (.spT (.lf 168838656 297868554) (.lf 200569354 354670422)) (.spT (.lf 167587379 289457998) (.lf 198622079 344544590)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_52_p1 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 167125571 282619195) (.lf 198074750 336780259)) (.spT (.lf 166718344 276862602) (.lf 197592112 330119851))) (.spC (.spT (.lf 166026935 272304510) (.lf 197687885 324815354)) (.spT (.lf 166676747 268618716) (.lf 198461615 320559842)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_52 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 175923647 321766390) (.lf 208502101 382850990)) (.spT (.lf 172187817 308557337) (.lf 204074450 366750442))) (.spC (.spT (.lf 168838656 297868554) (.lf 200569354 354670422)) (.spT (.lf 167587379 289457998) (.lf 198622079 344544590)))) (.spC (.spC (.spT (.lf 167125571 282619195) (.lf 198074750 336780259)) (.spT (.lf 166718344 276862602) (.lf 197592112 330119851))) (.spC (.spT (.lf 166026935 272304510) (.lf 197687885 324815354)) (.spT (.lf 166676747 268618716) (.lf 198461615 320559842))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B13_sub_52_p0 c4_B13_sub_52_p1)

private theorem c4_B13_sub_53_p0 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 334592956 612802237) (.lf 334592956 612802237)) (.lf 396554615 733627472)) (.spT (.lf 324376378 574821160) (.lf 384446077 685950104))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_53_p1 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 321019429 547617217) (.lf 382237087 655121398)) (.spT (.lf 323457403 529393649) (.lf 383356922 634217808))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_53 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 334592956 612802237) (.lf 334592956 612802237)) (.lf 396554615 733627472)) (.spT (.lf 324376378 574821160) (.lf 384446077 685950104))) (.spC (.spT (.lf 321019429 547617217) (.lf 382237087 655121398)) (.spT (.lf 323457403 529393649) (.lf 383356922 634217808)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B13_sub_53_p0 c4_B13_sub_53_p1)

theorem c4_B13_sub_54 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 631729345 1169432207) (.lf 631729345 1169432207)) (.lf 748716260 1400481366)) (.spT (.spC (.lf 619627250 1062698455) (.lf 619627250 1062698455)) (.lf 734373037 1272109517))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_55 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1167076737 2171600895) (.lf 1167076737 2171600895)) (.spC (.lf 1563240400 2974635347) (.lf 1563240400 2974635347))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_bot_s1_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 35685835 64642953) (.lf 35685835 64642953)) (.spC (.lf 34994249 62775671) (.lf 34994249 62775671))) (.spC (.spC (.lf 34446810 61044586) (.lf 34446810 61044586)) (.spC (.lf 33718127 59554099) (.lf 33718127 59554099)))) (.spC (.spC (.spC (.lf 33278918 58202396) (.lf 33278918 58202396)) (.spC (.lf 32891954 56977010) (.lf 32891954 56977010))) (.spC (.spC (.lf 32571733 55856301) (.lf 32571733 55856301)) (.spC (.lf 32318257 54874079) (.lf 32318257 54874079))))) (.spC (.spC (.spC (.spC (.lf 32094354 53950023) (.lf 32094354 53950023)) (.spC (.lf 31844593 53075858) (.lf 31844593 53075858))) (.spC (.spC (.lf 31658727 52331665) (.lf 31658727 52331665)) (.spC (.lf 31535301 51652823) (.lf 31535301 51652823)))) (.spC (.spC (.spC (.lf 31353140 50983493) (.lf 31353140 50983493)) (.spC (.lf 31261465 50433438) (.lf 31261465 50433438))) (.spC (.spC (.lf 31169938 49884217) (.lf 31169938 49884217)) (.spC (.lf 31109118 49397662) (.spC (.lf 31078738 49276142) (.lf 31078738 49276142))))))) = true) ∧
    (evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 60777930 110550431) (.lf 60777930 110550431)) (.spC (.lf 59953423 107605764) (.lf 59953423 107605764))) (.spC (.spC (.lf 59128916 105045776) (.lf 59128916 105045776)) (.spC (.lf 58103559 102767205) (.lf 58103559 102767205)))) (.spC (.spC (.spC (.lf 57506861 100772358) (.lf 57394543 100323085)) (.spC (.lf 57003396 98926320) (.spT (.lf 48939454 84744621) (.lf 56947729 98536649)))) (.spC (.spC (.lf 56671814 97321428) (.spT (.lf 48607219 83235625) (.lf 56561127 96934023))) (.spC (.spT (.lf 48465184 82504397) (.lf 56395850 96162767)) (.spT (.lf 48323473 81829766) (.lf 56230950 95448199)))))) (.spC (.spC (.spC (.spC (.spT (.lf 48205138 81237098) (.lf 56093251 94822183)) (.spT (.lf 48111079 80606904) (.lf 55983801 94165481))) (.spC (.spT (.lf 48017204 80032451) (.lf 55874564 93564572)) (.spT (.lf 47923512 79459225) (.lf 55765541 92964942)))) (.spC (.spC (.spT (.lf 47830184 79160096) (.lf 55656941 92422101)) (.spT (.lf 47736765 78588121) (.lf 55548236 91824224))) (.spC (.spT (.lf 47473555 78167395) (.lf 55494201 91390623)) (.spT (.lf 47427194 77692566) (.lf 55440008 90902881))))) (.spC (.spC (.spC (.spT (.lf 47381825 77251613) (.lf 55386973 90449290)) (.spT (.lf 47358689 77041596) (.lf 55359929 90016579))) (.spC (.spT (.lf 47119454 76615818) (.lf 55332937 89584475)) (.spT (.lf 47073439 76223213) (.lf 55278901 89179205)))) (.spC (.spC (.spT (.lf 47073439 75845540) (.lf 55278901 88801532)) (.spT (.lf 47050454 75473983) (.lf 55251909 88423649))) (.spC (.spT (.lf 47027514 75129958) (.lf 55224970 88073311)) (.spT (.lf 47027514 74779409) (.lf 55224970 87722761))))))) = true) ∧
    (evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 94318150 171752957) (.lf 110758929 202471253)) (.spT (.lf 93219298 167591936) (.lf 109468533 197524738))) (.spC (.spT (.lf 91456766 163631985) (.lf 108393204 193270752)) (.spT (.lf 90699857 160380385) (.lf 106509924 189504192)))) (.spC (.spC (.spT (.lf 89943697 158011109) (.lf 105621956 186066941)) (.spT (.lf 89418223 155192510) (.lf 105004885 183084432))) (.spC (.spT (.lf 88575546 152571591) (.lf 104494654 180327983)) (.spT (.lf 88230222 150642074) (.lf 104087267 177883664))))) (.spC (.spC (.spC (.spT (.lf 87544860 148852689) (.lf 103756871 175602507)) (.spT (.lf 87288881 147009481) (.lf 103453488 173681084))) (.spC (.spT (.lf 87161265 145232713) (.lf 103302241 171865322)) (.spT (.lf 87479319 144048529) (.lf 103201409 170252012)))) (.spC (.spC (.spT (.lf 87033775 142551715) (.lf 103151140 168742434)) (.spT (.lf 87033775 141192476) (.lf 103151140 167383195))) (.spC (.spT (.lf 87320516 140360513) (.lf 103251972 166173506)) (.spT (.lf 87320516 139352193) (.lf 103251972 164963522)))))) = true) ∧
    (evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 175923647 321766390) (.lf 208502101 382850990)) (.spT (.lf 172187817 308557337) (.lf 204074450 366750442))) (.spC (.spT (.lf 168838656 297868554) (.lf 200569354 354670422)) (.spT (.lf 167587379 289457998) (.lf 198622079 344544590)))) (.spC (.spC (.spT (.lf 167125571 282619195) (.lf 198074750 336780259)) (.spT (.lf 166718344 276862602) (.lf 197592112 330119851))) (.spC (.spT (.lf 166026935 272304510) (.lf 197687885 324815354)) (.spT (.lf 166676747 268618716) (.lf 198461615 320559842))))) = true) ∧
    (evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 334592956 612802237) (.lf 334592956 612802237)) (.lf 396554615 733627472)) (.spT (.lf 324376378 574821160) (.lf 384446077 685950104))) (.spC (.spT (.lf 321019429 547617217) (.lf 382237087 655121398)) (.spT (.lf 323457403 529393649) (.lf 383356922 634217808)))) = true) ∧
    (evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 631729345 1169432207) (.lf 631729345 1169432207)) (.lf 748716260 1400481366)) (.spT (.spC (.lf 619627250 1062698455) (.lf 619627250 1062698455)) (.lf 734373037 1272109517))) = true) ∧
    (evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1167076737 2171600895) (.lf 1167076737 2171600895)) (.spC (.lf 1563240400 2974635347) (.lf 1563240400 2974635347))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B13_sub_49, c4_B13_sub_50, c4_B13_sub_51, c4_B13_sub_52, c4_B13_sub_53, c4_B13_sub_54, c4_B13_sub_55, c4_B13_bot_s1_1⟩
