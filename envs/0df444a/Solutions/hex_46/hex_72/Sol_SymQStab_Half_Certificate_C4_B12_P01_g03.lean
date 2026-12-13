-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P01_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:10:07.06931+00:00
-- url     : https://prove2.me/submissions/80c5c9e4-b5a1-45dd-ad01-20a6a8690ad6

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
import Definitions.hex_b9.hex_4d.Def_YuHalf_Cert_Data_C4_B12_Base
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

private theorem c4_B12_sub_51_p0 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 61542667 110234844) (.lf 61542667 110234844)) (.spC (.lf 60707786 107432028) (.lf 60707786 107432028))) (.spC (.spC (.lf 59749269 104830867) (.lf 59749269 104830867)) (.spC (.lf 58427891 102647720) (.lf 58427891 102647720)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_51_p1 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 57844782 100603216) (.lf 57731804 100094814)) (.spC (.lf 57394628 98802600) (.spT (.lf 49227173 84481092) (.lf 57282529 98354204)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_51_p2 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 49036134 83700304) (.lf 57060228 97519578)) (.spT (.lf 48892613 82961392) (.lf 56893223 96740219))) (.spC (.spT (.lf 48797213 82266863) (.lf 56782211 96018805)) (.spT (.lf 48606970 81601014) (.lf 56560838 95299342)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_51_p3 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 48488034 81002287) (.lf 56422439 94667097)) (.spT (.lf 48393331 80587746) (.lf 56312239 94005896))) (.spC (.spT (.lf 48298858 80008968) (.lf 56202308 93400924)) (.spT (.lf 48204616 79486783) (.lf 56092645 92852608)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_51_p4 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 48110695 78965194) (.lf 55983354 92304977)) (.spT (.lf 47845240 78431508) (.lf 55928683 91758265))) (.spC (.spT (.lf 47798471 78007912) (.lf 55874012 91321641)) (.spT (.lf 47728590 77700734) (.lf 55792324 90777060)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_51_p5 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 47683024 77280898) (.lf 55739060 90344740)) (.spT (.lf 47418963 76831197) (.lf 55684653 89882288))) (.spC (.spT (.lf 47372700 76436402) (.lf 55630327 89474760)) (.spT (.lf 47349569 76035320) (.lf 55603164 89067311)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_51_p6 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 47326438 75661718) (.lf 55576000 88687343)) (.spT (.lf 47303318 75315132) (.lf 55548850 88334394))) (.spC (.spT (.lf 47303363 74962673) (.lf 55548903 87981947)) (.spT (.lf 47303363 74610068) (.lf 55548903 87629342)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_51 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 61542667 110234844) (.lf 61542667 110234844)) (.spC (.lf 60707786 107432028) (.lf 60707786 107432028))) (.spC (.spC (.lf 59749269 104830867) (.lf 59749269 104830867)) (.spC (.lf 58427891 102647720) (.lf 58427891 102647720)))) (.spC (.spC (.spC (.lf 57844782 100603216) (.lf 57731804 100094814)) (.spC (.lf 57394628 98802600) (.spT (.lf 49227173 84481092) (.lf 57282529 98354204)))) (.spC (.spC (.spT (.lf 49036134 83700304) (.lf 57060228 97519578)) (.spT (.lf 48892613 82961392) (.lf 56893223 96740219))) (.spC (.spT (.lf 48797213 82266863) (.lf 56782211 96018805)) (.spT (.lf 48606970 81601014) (.lf 56560838 95299342)))))) (.spC (.spC (.spC (.spC (.spT (.lf 48488034 81002287) (.lf 56422439 94667097)) (.spT (.lf 48393331 80587746) (.lf 56312239 94005896))) (.spC (.spT (.lf 48298858 80008968) (.lf 56202308 93400924)) (.spT (.lf 48204616 79486783) (.lf 56092645 92852608)))) (.spC (.spC (.spT (.lf 48110695 78965194) (.lf 55983354 92304977)) (.spT (.lf 47845240 78431508) (.lf 55928683 91758265))) (.spC (.spT (.lf 47798471 78007912) (.lf 55874012 91321641)) (.spT (.lf 47728590 77700734) (.lf 55792324 90777060))))) (.spC (.spC (.spC (.spT (.lf 47683024 77280898) (.lf 55739060 90344740)) (.spT (.lf 47418963 76831197) (.lf 55684653 89882288))) (.spC (.spT (.lf 47372700 76436402) (.lf 55630327 89474760)) (.spT (.lf 47349569 76035320) (.lf 55603164 89067311)))) (.spC (.spC (.spT (.lf 47326438 75661718) (.lf 55576000 88687343)) (.spT (.lf 47303318 75315132) (.lf 55548850 88334394))) (.spC (.spT (.lf 47303363 74962673) (.lf 55548903 87981947)) (.spT (.lf 47303363 74610068) (.lf 55548903 87629342))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B12_sub_51_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B12_sub_51_p1 c4_B12_sub_51_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B12_sub_51_p3 c4_B12_sub_51_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B12_sub_51_p5 c4_B12_sub_51_p6)))

private theorem c4_B12_sub_52_p0 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 95437814 171312617) (.lf 112073763 201957786)) (.spT (.lf 94325917 166882031) (.lf 110768050 197170169))) (.spC (.spT (.lf 93208296 163775571) (.lf 109455614 192849719)) (.spT (.lf 91232783 160282588) (.lf 107135745 189159019)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_52_p1 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 90583415 157528681) (.lf 106373184 185784058)) (.spT (.lf 89641623 154641057) (.lf 105752329 182731520))) (.spC (.spT (.lf 89118757 152544506) (.lf 105135492 180060436)) (.spT (.lf 89180400 150601556) (.lf 104725607 177601126)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_52_p2 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 88123851 148431256) (.lf 104443083 175357988)) (.spT (.lf 87866179 146677654) (.lf 104137694 173525653))) (.spC (.spT (.lf 88100727 145205674) (.lf 103934498 171595292)) (.spT (.lf 87609177 143659727) (.lf 103833098 170023600)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_52_p3 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 87929409 142627418) (.lf 103732391 168560516)) (.spT (.lf 87929409 141209202) (.lf 103732391 167142300))) (.spC (.spT (.lf 87812478 140171558) (.lf 103833692 165927180)) (.spT (.lf 88015278 139258957) (.lf 103833692 164811779)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_52 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 95437814 171312617) (.lf 112073763 201957786)) (.spT (.lf 94325917 166882031) (.lf 110768050 197170169))) (.spC (.spT (.lf 93208296 163775571) (.lf 109455614 192849719)) (.spT (.lf 91232783 160282588) (.lf 107135745 189159019)))) (.spC (.spC (.spT (.lf 90583415 157528681) (.lf 106373184 185784058)) (.spT (.lf 89641623 154641057) (.lf 105752329 182731520))) (.spC (.spT (.lf 89118757 152544506) (.lf 105135492 180060436)) (.spT (.lf 89180400 150601556) (.lf 104725607 177601126))))) (.spC (.spC (.spC (.spT (.lf 88123851 148431256) (.lf 104443083 175357988)) (.spT (.lf 87866179 146677654) (.lf 104137694 173525653))) (.spC (.spT (.lf 88100727 145205674) (.lf 103934498 171595292)) (.spT (.lf 87609177 143659727) (.lf 103833098 170023600)))) (.spC (.spC (.spT (.lf 87929409 142627418) (.lf 103732391 168560516)) (.spT (.lf 87929409 141209202) (.lf 103732391 167142300))) (.spC (.spT (.lf 87812478 140171558) (.lf 103833692 165927180)) (.spT (.lf 88015278 139258957) (.lf 103833692 164811779)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B12_sub_52_p0 c4_B12_sub_52_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B12_sub_52_p2 c4_B12_sub_52_p3))

private theorem c4_B12_sub_53_p0 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 178020291 320848936) (.lf 210987012 381837369)) (.spT (.lf 173485773 307964337) (.lf 206089828 366329620))) (.spC (.spT (.lf 169889053 297469334) (.lf 201817158 353836236)) (.spT (.lf 168958066 289265297) (.lf 200246597 344020226)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_53_p1 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 168160159 281703211) (.lf 199300929 336199559)) (.spT (.lf 166973790 276881855) (.lf 198815303 329692170))) (.spC (.spT (.lf 167832041 273080779) (.lf 198912049 324362791)) (.spT (.lf 168324218 268847153) (.lf 199495369 320279553)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_53 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 178020291 320848936) (.lf 210987012 381837369)) (.spT (.lf 173485773 307964337) (.lf 206089828 366329620))) (.spC (.spT (.lf 169889053 297469334) (.lf 201817158 353836236)) (.spT (.lf 168958066 289265297) (.lf 200246597 344020226)))) (.spC (.spC (.spT (.lf 168160159 281703211) (.lf 199300929 336199559)) (.spT (.lf 166973790 276881855) (.lf 198815303 329692170))) (.spC (.spT (.lf 167832041 273080779) (.lf 198912049 324362791)) (.spT (.lf 168324218 268847153) (.lf 199495369 320279553))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B12_sub_53_p0 c4_B12_sub_53_p1)

private theorem c4_B12_sub_54_p0 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 338650631 613112503) (.lf 338650631 613112503)) (.lf 401363710 732267355)) (.spT (.lf 326394703 572283302) (.lf 386838167 684103709))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_54_p1 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 322888593 547507996) (.lf 384462696 654136322)) (.spT (.lf 325182756 529786375) (.lf 385401784 633664200))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_54 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 338650631 613112503) (.lf 338650631 613112503)) (.lf 401363710 732267355)) (.spT (.lf 326394703 572283302) (.lf 386838167 684103709))) (.spC (.spT (.lf 322888593 547507996) (.lf 384462696 654136322)) (.spT (.lf 325182756 529786375) (.lf 385401784 633664200)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B12_sub_54_p0 c4_B12_sub_54_p1)

theorem c4_B12_sub_55 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 637826875 1166148415) (.lf 637826875 1166148415)) (.lf 755942963 1396474786)) (.spT (.spC (.lf 623220153 1063225121) (.lf 623220153 1063225121)) (.lf 738631292 1270965172))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_56 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1179017581 2173402614) (.lf 1172109275 2083594634)) (.spC (.lf 1573826221 2968428231) (.lf 1573826221 2968428231))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_bot_s1_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B12_sub_58_p0 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 15460842 24306694) (.lf 19593939 30735956)) (.spT (.spC (.lf 15423151 24188621) (.lf 15423151 24188621)) (.lf 19546172 30602209))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_58_p1 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 15393057 24077165) (.lf 15393057 24077165)) (.lf 19508033 30478238)) (.spT (.spC (.lf 15348004 23972190) (.spT (.lf 13335593 20848538) (.lf 15377981 23972190))) (.lf 19450936 30354529))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_58_p2 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13309648 20798270) (.lf 15348062 23915845)) (.spT (.lf 13296675 20741472) (.lf 15333103 23856009))) (.lf 19413093 30240889)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_58_p3 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13283678 20691583) (.lf 15318115 23803075)) (.spT (.lf 13257783 20637928) (.lf 15288255 23743355))) (.lf 19375214 30108312)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_58_p4 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13244836 20472794) (.lf 15273325 23694511)) (.spT (.lf 13218993 20419477) (.lf 15243523 23634908))) (.lf 19337409 29994896)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_58_p5 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13199648 20368013) (.lf 15221216 23578738)) (.spT (.lf 13180303 20380038) (.lf 15198908 23526687))) (.lf 19299677 29881701)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_58_p6 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13108014 20326897) (.lf 15183944 23470448)) (.spT (.lf 13141584 20281094) (.lf 15154259 23418499))) (.lf 19261829 29768472)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_58_p7 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13069687 20227063) (.lf 15139547 23361422)) (.spT (.lf 13056911 20178330) (.lf 15124748 23309625))) (.lf 19205508 29655830)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_58_p8 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13090400 20077130) (.lf 15095236 23261281)) (.spT (.lf 13018683 20028550) (.lf 15080466 23209585))) (.lf 19168034 29543407)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_58_p9 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13052074 19979136) (.lf 15051040 23153965)) (.spT (.lf 12980555 19930651) (.lf 15036299 23102370))) (.lf 19130633 29431204)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_58_p10 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12961577 19887182) (.lf 15014316 23054264)) (.spT (.lf 12988330 19836090) (.lf 14977534 22995413))) (.lf 19093304 29319254)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_58_p11 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12923585 19788490) (.lf 14970307 22946289)) (.spT (.lf 12910902 19747516) (.lf 14955616 22902216))) (.lf 19065362 29216803)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_58_p12 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12891166 19703440) (.lf 14932753 22853318)) (.spT (.lf 12878564 19662728) (.lf 14918156 22809527))) (.lf 19037421 29114569)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_58_p13 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12853460 19606860) (.lf 14889076 22747525)) (.spT (.lf 12840883 19566228) (.lf 14874507 22703819))) (.lf 19000311 29012516)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_58 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 15460842 24306694) (.lf 19593939 30735956)) (.spT (.spC (.lf 15423151 24188621) (.lf 15423151 24188621)) (.lf 19546172 30602209))) (.spC (.spT (.spC (.lf 15393057 24077165) (.lf 15393057 24077165)) (.lf 19508033 30478238)) (.spT (.spC (.lf 15348004 23972190) (.spT (.lf 13335593 20848538) (.lf 15377981 23972190))) (.lf 19450936 30354529)))) (.spC (.spC (.spT (.spC (.spT (.lf 13309648 20798270) (.lf 15348062 23915845)) (.spT (.lf 13296675 20741472) (.lf 15333103 23856009))) (.lf 19413093 30240889)) (.spT (.spC (.spT (.lf 13283678 20691583) (.lf 15318115 23803075)) (.spT (.lf 13257783 20637928) (.lf 15288255 23743355))) (.lf 19375214 30108312))) (.spC (.spT (.spC (.spT (.lf 13244836 20472794) (.lf 15273325 23694511)) (.spT (.lf 13218993 20419477) (.lf 15243523 23634908))) (.lf 19337409 29994896)) (.spT (.spC (.spT (.lf 13199648 20368013) (.lf 15221216 23578738)) (.spT (.lf 13180303 20380038) (.lf 15198908 23526687))) (.lf 19299677 29881701))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13108014 20326897) (.lf 15183944 23470448)) (.spT (.lf 13141584 20281094) (.lf 15154259 23418499))) (.lf 19261829 29768472)) (.spT (.spC (.spT (.lf 13069687 20227063) (.lf 15139547 23361422)) (.spT (.lf 13056911 20178330) (.lf 15124748 23309625))) (.lf 19205508 29655830))) (.spC (.spT (.spC (.spT (.lf 13090400 20077130) (.lf 15095236 23261281)) (.spT (.lf 13018683 20028550) (.lf 15080466 23209585))) (.lf 19168034 29543407)) (.spT (.spC (.spT (.lf 13052074 19979136) (.lf 15051040 23153965)) (.spT (.lf 12980555 19930651) (.lf 15036299 23102370))) (.lf 19130633 29431204)))) (.spC (.spC (.spT (.spC (.spT (.lf 12961577 19887182) (.lf 15014316 23054264)) (.spT (.lf 12988330 19836090) (.lf 14977534 22995413))) (.lf 19093304 29319254)) (.spT (.spC (.spT (.lf 12923585 19788490) (.lf 14970307 22946289)) (.spT (.lf 12910902 19747516) (.lf 14955616 22902216))) (.lf 19065362 29216803))) (.spC (.spT (.spC (.spT (.lf 12891166 19703440) (.lf 14932753 22853318)) (.spT (.lf 12878564 19662728) (.lf 14918156 22809527))) (.lf 19037421 29114569)) (.spT (.spC (.spT (.lf 12853460 19606860) (.lf 14889076 22747525)) (.spT (.lf 12840883 19566228) (.lf 14874507 22703819))) (.lf 19000311 29012516)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) c4_B12_sub_58_p0 c4_B12_sub_58_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) c4_B12_sub_58_p2 c4_B12_sub_58_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) c4_B12_sub_58_p4 c4_B12_sub_58_p5))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) c4_B12_sub_58_p6 c4_B12_sub_58_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) c4_B12_sub_58_p8 c4_B12_sub_58_p9)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) c4_B12_sub_58_p10 c4_B12_sub_58_p11) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) c4_B12_sub_58_p12 c4_B12_sub_58_p13))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 61542667 110234844) (.lf 61542667 110234844)) (.spC (.lf 60707786 107432028) (.lf 60707786 107432028))) (.spC (.spC (.lf 59749269 104830867) (.lf 59749269 104830867)) (.spC (.lf 58427891 102647720) (.lf 58427891 102647720)))) (.spC (.spC (.spC (.lf 57844782 100603216) (.lf 57731804 100094814)) (.spC (.lf 57394628 98802600) (.spT (.lf 49227173 84481092) (.lf 57282529 98354204)))) (.spC (.spC (.spT (.lf 49036134 83700304) (.lf 57060228 97519578)) (.spT (.lf 48892613 82961392) (.lf 56893223 96740219))) (.spC (.spT (.lf 48797213 82266863) (.lf 56782211 96018805)) (.spT (.lf 48606970 81601014) (.lf 56560838 95299342)))))) (.spC (.spC (.spC (.spC (.spT (.lf 48488034 81002287) (.lf 56422439 94667097)) (.spT (.lf 48393331 80587746) (.lf 56312239 94005896))) (.spC (.spT (.lf 48298858 80008968) (.lf 56202308 93400924)) (.spT (.lf 48204616 79486783) (.lf 56092645 92852608)))) (.spC (.spC (.spT (.lf 48110695 78965194) (.lf 55983354 92304977)) (.spT (.lf 47845240 78431508) (.lf 55928683 91758265))) (.spC (.spT (.lf 47798471 78007912) (.lf 55874012 91321641)) (.spT (.lf 47728590 77700734) (.lf 55792324 90777060))))) (.spC (.spC (.spC (.spT (.lf 47683024 77280898) (.lf 55739060 90344740)) (.spT (.lf 47418963 76831197) (.lf 55684653 89882288))) (.spC (.spT (.lf 47372700 76436402) (.lf 55630327 89474760)) (.spT (.lf 47349569 76035320) (.lf 55603164 89067311)))) (.spC (.spC (.spT (.lf 47326438 75661718) (.lf 55576000 88687343)) (.spT (.lf 47303318 75315132) (.lf 55548850 88334394))) (.spC (.spT (.lf 47303363 74962673) (.lf 55548903 87981947)) (.spT (.lf 47303363 74610068) (.lf 55548903 87629342))))))) = true) ∧
    (evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 95437814 171312617) (.lf 112073763 201957786)) (.spT (.lf 94325917 166882031) (.lf 110768050 197170169))) (.spC (.spT (.lf 93208296 163775571) (.lf 109455614 192849719)) (.spT (.lf 91232783 160282588) (.lf 107135745 189159019)))) (.spC (.spC (.spT (.lf 90583415 157528681) (.lf 106373184 185784058)) (.spT (.lf 89641623 154641057) (.lf 105752329 182731520))) (.spC (.spT (.lf 89118757 152544506) (.lf 105135492 180060436)) (.spT (.lf 89180400 150601556) (.lf 104725607 177601126))))) (.spC (.spC (.spC (.spT (.lf 88123851 148431256) (.lf 104443083 175357988)) (.spT (.lf 87866179 146677654) (.lf 104137694 173525653))) (.spC (.spT (.lf 88100727 145205674) (.lf 103934498 171595292)) (.spT (.lf 87609177 143659727) (.lf 103833098 170023600)))) (.spC (.spC (.spT (.lf 87929409 142627418) (.lf 103732391 168560516)) (.spT (.lf 87929409 141209202) (.lf 103732391 167142300))) (.spC (.spT (.lf 87812478 140171558) (.lf 103833692 165927180)) (.spT (.lf 88015278 139258957) (.lf 103833692 164811779)))))) = true) ∧
    (evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 178020291 320848936) (.lf 210987012 381837369)) (.spT (.lf 173485773 307964337) (.lf 206089828 366329620))) (.spC (.spT (.lf 169889053 297469334) (.lf 201817158 353836236)) (.spT (.lf 168958066 289265297) (.lf 200246597 344020226)))) (.spC (.spC (.spT (.lf 168160159 281703211) (.lf 199300929 336199559)) (.spT (.lf 166973790 276881855) (.lf 198815303 329692170))) (.spC (.spT (.lf 167832041 273080779) (.lf 198912049 324362791)) (.spT (.lf 168324218 268847153) (.lf 199495369 320279553))))) = true) ∧
    (evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 338650631 613112503) (.lf 338650631 613112503)) (.lf 401363710 732267355)) (.spT (.lf 326394703 572283302) (.lf 386838167 684103709))) (.spC (.spT (.lf 322888593 547507996) (.lf 384462696 654136322)) (.spT (.lf 325182756 529786375) (.lf 385401784 633664200)))) = true) ∧
    (evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 637826875 1166148415) (.lf 637826875 1166148415)) (.lf 755942963 1396474786)) (.spT (.spC (.lf 623220153 1063225121) (.lf 623220153 1063225121)) (.lf 738631292 1270965172))) = true) ∧
    (evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1179017581 2173402614) (.lf 1172109275 2083594634)) (.spC (.lf 1573826221 2968428231) (.lf 1573826221 2968428231))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 15460842 24306694) (.lf 19593939 30735956)) (.spT (.spC (.lf 15423151 24188621) (.lf 15423151 24188621)) (.lf 19546172 30602209))) (.spC (.spT (.spC (.lf 15393057 24077165) (.lf 15393057 24077165)) (.lf 19508033 30478238)) (.spT (.spC (.lf 15348004 23972190) (.spT (.lf 13335593 20848538) (.lf 15377981 23972190))) (.lf 19450936 30354529)))) (.spC (.spC (.spT (.spC (.spT (.lf 13309648 20798270) (.lf 15348062 23915845)) (.spT (.lf 13296675 20741472) (.lf 15333103 23856009))) (.lf 19413093 30240889)) (.spT (.spC (.spT (.lf 13283678 20691583) (.lf 15318115 23803075)) (.spT (.lf 13257783 20637928) (.lf 15288255 23743355))) (.lf 19375214 30108312))) (.spC (.spT (.spC (.spT (.lf 13244836 20472794) (.lf 15273325 23694511)) (.spT (.lf 13218993 20419477) (.lf 15243523 23634908))) (.lf 19337409 29994896)) (.spT (.spC (.spT (.lf 13199648 20368013) (.lf 15221216 23578738)) (.spT (.lf 13180303 20380038) (.lf 15198908 23526687))) (.lf 19299677 29881701))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13108014 20326897) (.lf 15183944 23470448)) (.spT (.lf 13141584 20281094) (.lf 15154259 23418499))) (.lf 19261829 29768472)) (.spT (.spC (.spT (.lf 13069687 20227063) (.lf 15139547 23361422)) (.spT (.lf 13056911 20178330) (.lf 15124748 23309625))) (.lf 19205508 29655830))) (.spC (.spT (.spC (.spT (.lf 13090400 20077130) (.lf 15095236 23261281)) (.spT (.lf 13018683 20028550) (.lf 15080466 23209585))) (.lf 19168034 29543407)) (.spT (.spC (.spT (.lf 13052074 19979136) (.lf 15051040 23153965)) (.spT (.lf 12980555 19930651) (.lf 15036299 23102370))) (.lf 19130633 29431204)))) (.spC (.spC (.spT (.spC (.spT (.lf 12961577 19887182) (.lf 15014316 23054264)) (.spT (.lf 12988330 19836090) (.lf 14977534 22995413))) (.lf 19093304 29319254)) (.spT (.spC (.spT (.lf 12923585 19788490) (.lf 14970307 22946289)) (.spT (.lf 12910902 19747516) (.lf 14955616 22902216))) (.lf 19065362 29216803))) (.spC (.spT (.spC (.spT (.lf 12891166 19703440) (.lf 14932753 22853318)) (.spT (.lf 12878564 19662728) (.lf 14918156 22809527))) (.lf 19037421 29114569)) (.spT (.spC (.spT (.lf 12853460 19606860) (.lf 14889076 22747525)) (.spT (.lf 12840883 19566228) (.lf 14874507 22703819))) (.lf 19000311 29012516)))))) = true) :=
  ⟨c4_B12_sub_51, c4_B12_sub_52, c4_B12_sub_53, c4_B12_sub_54, c4_B12_sub_55, c4_B12_sub_56, c4_B12_bot_s1_1, c4_B12_sub_58⟩
