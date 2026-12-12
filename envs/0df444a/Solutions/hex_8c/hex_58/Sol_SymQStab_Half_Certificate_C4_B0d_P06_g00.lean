-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P06_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:34:43.288001+00:00
-- url     : https://prove2.me/submissions/3788c6d3-1657-42c0-8a56-784bb25d9c01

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

private theorem c4_B0d_sub_101_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56486143 56486143) (.lf 60085849 63050010)) (.spT (.lf 56342533 56342533) (.lf 59909730 62873891))) (.lf 82041343 82041343)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_101_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56202968 56202968) (.lf 59763823 62730647)) (.spT (.lf 56067332 56067332) (.lf 59646982 62613807))) (.lf 81692759 81692759)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_101_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55935508 55935508) (.lf 59521301 62519471)) (.spT (.lf 55807389 55807389) (.lf 59347516 62345686))) (.lf 81365014 81365014)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_101_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55682870 55682870) (.lf 59212181 62213423)) (.spT (.lf 55561848 55561848) (.lf 59096306 62097548))) (.lf 81056927 81056927)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_101_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55444228 55444228) (.lf 58982386 61951419)) (.spT (.lf 55329915 55329915) (.lf 58866961 61835994))) (.lf 80767410 80767410)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_101_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55218820 55218820) (.lf 58752421 61689903)) (.spT (.lf 55110855 55110855) (.lf 58666147 61574871))) (.lf 80495454 80495454)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_101_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55005937 55005937) (.lf 58551914 61457689)) (.spT (.lf 54903987 54903987) (.lf 58437219 61342994))) (.lf 80240125 80240125)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_101_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54804925 54804925) (.lf 58380709 61221554)) (.spT (.lf 54708677 54708677) (.lf 58266349 61107194))) (.lf 80000555 80000555)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_101_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54615171 54615171) (.lf 58213962 61023183)) (.spT (.lf 54524338 54524338) (.lf 58099928 60909150))) (.lf 79775937 79775937)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_101_p9 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54436109 54436109) (.lf 58006276 60821261)) (.spT (.lf 54350421 54350421) (.lf 57921389 60708078))) (.lf 79565521 79565521)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_101_p10 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54267210 54267210) (.lf 57864659 60619730)) (.spT (.lf 54186415 54186415) (.lf 57779979 60535050))) (.lf 79368607 79368607)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_101_p11 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54107979 54107979) (.lf 57723636 60446844)) (.spT (.lf 54031844 54031844) (.lf 57639121 60334158))) (.lf 79184544 79184544)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_101_p12 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53957955 53957955) (.lf 57582252 60273486)) (.spT (.lf 53886261 53886261) (.lf 57497945 60161076))) (.lf 79012720 79012720)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_101_p13 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53816709 53816709) (.lf 57441849 60096574)) (.spT (.lf 53749250 53749250) (.lf 57385754 60040479))) (.lf 78852568 78852568)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_101_p14 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53683836 53683836) (.lf 57329836 59957670)) (.spT (.lf 53620420 53620420) (.lf 57273849 59873691))) (.lf 78703552 78703552)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_101_p15 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53558958 53558958) (.lf 57189993 59813881)) (.spT (.lf 53499406 53499406) (.lf 57134089 59730025))) (.lf 78565174 78565174)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_101 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56486143 56486143) (.lf 60085849 63050010)) (.spT (.lf 56342533 56342533) (.lf 59909730 62873891))) (.lf 82041343 82041343)) (.spT (.spC (.spT (.lf 56202968 56202968) (.lf 59763823 62730647)) (.spT (.lf 56067332 56067332) (.lf 59646982 62613807))) (.lf 81692759 81692759))) (.spC (.spT (.spC (.spT (.lf 55935508 55935508) (.lf 59521301 62519471)) (.spT (.lf 55807389 55807389) (.lf 59347516 62345686))) (.lf 81365014 81365014)) (.spT (.spC (.spT (.lf 55682870 55682870) (.lf 59212181 62213423)) (.spT (.lf 55561848 55561848) (.lf 59096306 62097548))) (.lf 81056927 81056927)))) (.spC (.spC (.spT (.spC (.spT (.lf 55444228 55444228) (.lf 58982386 61951419)) (.spT (.lf 55329915 55329915) (.lf 58866961 61835994))) (.lf 80767410 80767410)) (.spT (.spC (.spT (.lf 55218820 55218820) (.lf 58752421 61689903)) (.spT (.lf 55110855 55110855) (.lf 58666147 61574871))) (.lf 80495454 80495454))) (.spC (.spT (.spC (.spT (.lf 55005937 55005937) (.lf 58551914 61457689)) (.spT (.lf 54903987 54903987) (.lf 58437219 61342994))) (.lf 80240125 80240125)) (.spT (.spC (.spT (.lf 54804925 54804925) (.lf 58380709 61221554)) (.spT (.lf 54708677 54708677) (.lf 58266349 61107194))) (.lf 80000555 80000555))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 54615171 54615171) (.lf 58213962 61023183)) (.spT (.lf 54524338 54524338) (.lf 58099928 60909150))) (.lf 79775937 79775937)) (.spT (.spC (.spT (.lf 54436109 54436109) (.lf 58006276 60821261)) (.spT (.lf 54350421 54350421) (.lf 57921389 60708078))) (.lf 79565521 79565521))) (.spC (.spT (.spC (.spT (.lf 54267210 54267210) (.lf 57864659 60619730)) (.spT (.lf 54186415 54186415) (.lf 57779979 60535050))) (.lf 79368607 79368607)) (.spT (.spC (.spT (.lf 54107979 54107979) (.lf 57723636 60446844)) (.spT (.lf 54031844 54031844) (.lf 57639121 60334158))) (.lf 79184544 79184544)))) (.spC (.spC (.spT (.spC (.spT (.lf 53957955 53957955) (.lf 57582252 60273486)) (.spT (.lf 53886261 53886261) (.lf 57497945 60161076))) (.lf 79012720 79012720)) (.spT (.spC (.spT (.lf 53816709 53816709) (.lf 57441849 60096574)) (.spT (.lf 53749250 53749250) (.lf 57385754 60040479))) (.lf 78852568 78852568))) (.spC (.spT (.spC (.spT (.lf 53683836 53683836) (.lf 57329836 59957670)) (.spT (.lf 53620420 53620420) (.lf 57273849 59873691))) (.lf 78703552 78703552)) (.spT (.spC (.spT (.lf 53558958 53558958) (.lf 57189993 59813881)) (.spT (.lf 53499406 53499406) (.lf 57134089 59730025))) (.lf 78565174 78565174)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) c4_B0d_sub_101_p0 c4_B0d_sub_101_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) c4_B0d_sub_101_p2 c4_B0d_sub_101_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) c4_B0d_sub_101_p4 c4_B0d_sub_101_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) c4_B0d_sub_101_p6 c4_B0d_sub_101_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) c4_B0d_sub_101_p8 c4_B0d_sub_101_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) c4_B0d_sub_101_p10 c4_B0d_sub_101_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) c4_B0d_sub_101_p12 c4_B0d_sub_101_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) c4_B0d_sub_101_p14 c4_B0d_sub_101_p15))))

private theorem c4_B0d_sub_102_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 114257131 114257131) (.lf 121905910 128832924)) (.spT (.lf 113100749 113100749) (.lf 120602737 127411281))) (.spC (.lf 163606359 174547233) (.lf 163606359 174547233))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_102_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 112023443 112023443) (.lf 119546836 126228950)) (.spT (.lf 111018643 111018643) (.lf 118499201 125064911))) (.spC (.lf 160752759 171378724) (.lf 160752759 171378724))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_102_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110080488 110080488) (.lf 117697313 124089075)) (.spT (.lf 109203741 109203741) (.lf 116779595 123056642))) (.spC (.lf 158419990 168468941) (.lf 158419990 168468941))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_102_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108383701 108383701) (.lf 116018630 122050274)) (.spT (.lf 107616140 107616140) (.lf 115173834 121205478))) (.spC (.lf 156270882 166023260) (.lf 156270882 166023260))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_102_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106897243 106897243) (.lf 114354014 120370623)) (.spT (.lf 106223562 106223562) (.lf 113742198 119591948))) (.spC (.lf 154328400 163797015) (.lf 154328400 163797015))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_102_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105591968 105591968) (.lf 113022706 118892354)) (.spT (.lf 104999619 104999619) (.lf 112472450 118342097))) (.spC (.lf 152680232 161995957) (.lf 152680232 161995957))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_102_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104443926 104443926) (.lf 111815298 117674393)) (.spT (.lf 103922526 103922526) (.lf 111270389 117183975))) (.spC (.lf 151196389 160491925) (.lf 151196389 160491925))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_102_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103433258 103433258) (.lf 110728658 116655119)) (.spT (.lf 102974141 102974141) (.lf 110189045 116115505))) (.spC (.lf 149727036 159002581) (.lf 149727036 159002581))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_102_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102543357 102543357) (.lf 109685864 115632895)) (.spT (.lf 102139234 102139234) (.lf 109364519 115365107))) (.spC (.lf 149112119 157931266) (.lf 149112119 157931266))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_102_p9 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101760231 101760231) (.lf 108833107 114800413)) (.spT (.lf 101404926 101404926) (.lf 108514260 114481566))) (.lf 147952842 156823075)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_102_p10 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101072007 101072007) (.lf 108166465 114237474)) (.spT (.lf 100760257 100760257) (.lf 107742283 113813292))) (.lf 146946060 155867651)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_102_p11 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100468548 100468548) (.lf 107408728 113517984)) (.spT (.lf 100195836 100195836) (.lf 107146500 113150864))) (.lf 146511445 155485636)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_102_p12 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 99941147 99941147) (.lf 106963461 112879886)) (.spT (.lf 99703576 99703576) (.lf 106753523 112564979))) (.lf 145454360 154297399)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_102_p13 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 99482282 99482282) (.lf 106526116 112335399)) (.spT (.lf 99276477 99276477) (.lf 106317854 112023006))) (.lf 144958171 153611624)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_102_p14 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 99085427 99085427) (.lf 106162697 111863253)) (.spT (.lf 98908445 98908445) (.lf 105955145 111603813))) (.lf 144463638 153050549)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_102_p15 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 98744889 98744889) (.lf 105851977 111414256)) (.spT (.lf 98594157 98594157) (.lf 105748403 111258896))) (.lf 144181757 152521188)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_102 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 114257131 114257131) (.lf 121905910 128832924)) (.spT (.lf 113100749 113100749) (.lf 120602737 127411281))) (.spC (.lf 163606359 174547233) (.lf 163606359 174547233))) (.spT (.spC (.spT (.lf 112023443 112023443) (.lf 119546836 126228950)) (.spT (.lf 111018643 111018643) (.lf 118499201 125064911))) (.spC (.lf 160752759 171378724) (.lf 160752759 171378724)))) (.spC (.spT (.spC (.spT (.lf 110080488 110080488) (.lf 117697313 124089075)) (.spT (.lf 109203741 109203741) (.lf 116779595 123056642))) (.spC (.lf 158419990 168468941) (.lf 158419990 168468941))) (.spT (.spC (.spT (.lf 108383701 108383701) (.lf 116018630 122050274)) (.spT (.lf 107616140 107616140) (.lf 115173834 121205478))) (.spC (.lf 156270882 166023260) (.lf 156270882 166023260))))) (.spC (.spC (.spT (.spC (.spT (.lf 106897243 106897243) (.lf 114354014 120370623)) (.spT (.lf 106223562 106223562) (.lf 113742198 119591948))) (.spC (.lf 154328400 163797015) (.lf 154328400 163797015))) (.spT (.spC (.spT (.lf 105591968 105591968) (.lf 113022706 118892354)) (.spT (.lf 104999619 104999619) (.lf 112472450 118342097))) (.spC (.lf 152680232 161995957) (.lf 152680232 161995957)))) (.spC (.spT (.spC (.spT (.lf 104443926 104443926) (.lf 111815298 117674393)) (.spT (.lf 103922526 103922526) (.lf 111270389 117183975))) (.spC (.lf 151196389 160491925) (.lf 151196389 160491925))) (.spT (.spC (.spT (.lf 103433258 103433258) (.lf 110728658 116655119)) (.spT (.lf 102974141 102974141) (.lf 110189045 116115505))) (.spC (.lf 149727036 159002581) (.lf 149727036 159002581)))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 102543357 102543357) (.lf 109685864 115632895)) (.spT (.lf 102139234 102139234) (.lf 109364519 115365107))) (.spC (.lf 149112119 157931266) (.lf 149112119 157931266))) (.spT (.spC (.spT (.lf 101760231 101760231) (.lf 108833107 114800413)) (.spT (.lf 101404926 101404926) (.lf 108514260 114481566))) (.lf 147952842 156823075))) (.spC (.spT (.spC (.spT (.lf 101072007 101072007) (.lf 108166465 114237474)) (.spT (.lf 100760257 100760257) (.lf 107742283 113813292))) (.lf 146946060 155867651)) (.spT (.spC (.spT (.lf 100468548 100468548) (.lf 107408728 113517984)) (.spT (.lf 100195836 100195836) (.lf 107146500 113150864))) (.lf 146511445 155485636)))) (.spC (.spC (.spT (.spC (.spT (.lf 99941147 99941147) (.lf 106963461 112879886)) (.spT (.lf 99703576 99703576) (.lf 106753523 112564979))) (.lf 145454360 154297399)) (.spT (.spC (.spT (.lf 99482282 99482282) (.lf 106526116 112335399)) (.spT (.lf 99276477 99276477) (.lf 106317854 112023006))) (.lf 144958171 153611624))) (.spC (.spT (.spC (.spT (.lf 99085427 99085427) (.lf 106162697 111863253)) (.spT (.lf 98908445 98908445) (.lf 105955145 111603813))) (.lf 144463638 153050549)) (.spT (.spC (.spT (.lf 98744889 98744889) (.lf 105851977 111414256)) (.spT (.lf 98594157 98594157) (.lf 105748403 111258896))) (.lf 144181757 152521188)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) c4_B0d_sub_102_p0 c4_B0d_sub_102_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) c4_B0d_sub_102_p2 c4_B0d_sub_102_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) c4_B0d_sub_102_p4 c4_B0d_sub_102_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) c4_B0d_sub_102_p6 c4_B0d_sub_102_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) c4_B0d_sub_102_p8 c4_B0d_sub_102_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) c4_B0d_sub_102_p10 c4_B0d_sub_102_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) c4_B0d_sub_102_p12 c4_B0d_sub_102_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) c4_B0d_sub_102_p14 c4_B0d_sub_102_p15))))

private theorem c4_B0d_sub_103_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 213537120 213537120) (.lf 227322744 244227125)) (.spT (.lf 209844441 209844441) (.lf 223373121 239838655))) (.spC (.lf 307908055 336254965) (.lf 305502523 332646668))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_103_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 206645007 206645007) (.lf 220336705 236012547)) (.spT (.lf 203864066 203864066) (.lf 217347641 232596474))) (.spC (.lf 299602250 325984949) (.lf 297846768 323059146))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_103_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 201441348 201441348) (.lf 214981892 229733237)) (.spT (.lf 199327720 199327720) (.lf 212994225 227013272))) (.spC (.lf 293601295 317384320) (.lf 293601295 317384320))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_103_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 197482727 197482727) (.lf 211136667 224873806)) (.spT (.lf 195872763 195872763) (.lf 209697566 223023533))) (.spC (.lf 288490247 311204634) (.lf 288490247 311204634))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_103_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 194469681 194469681) (.lf 207979001 221218165)) (.spT (.lf 193249730 193249730) (.lf 206766295 220207577))) (.spC (.lf 284942559 305728700) (.lf 284942559 305728700))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_103_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 192192733 192192733) (.lf 205558295 219126895)) (.spT (.lf 191281441 191281441) (.lf 204359704 218028187))) (.spC (.lf 282577499 303557849) (.lf 282577499 303557849))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_103_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 190501023 190501023) (.lf 203418449 217222090)) (.spT (.lf 189838660 189838660) (.lf 202722151 216525792))) (.spC (.lf 280110686 301061512) (.lf 280110686 301061512))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_103_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 189283216 189283216) (.lf 202330072 215846209)) (.spT (.lf 188824974 188824974) (.lf 201934510 215153975))) (.spC (.lf 278475799 299639472) (.lf 278475799 299639472))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_103 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 213537120 213537120) (.lf 227322744 244227125)) (.spT (.lf 209844441 209844441) (.lf 223373121 239838655))) (.spC (.lf 307908055 336254965) (.lf 305502523 332646668))) (.spT (.spC (.spT (.lf 206645007 206645007) (.lf 220336705 236012547)) (.spT (.lf 203864066 203864066) (.lf 217347641 232596474))) (.spC (.lf 299602250 325984949) (.lf 297846768 323059146)))) (.spC (.spT (.spC (.spT (.lf 201441348 201441348) (.lf 214981892 229733237)) (.spT (.lf 199327720 199327720) (.lf 212994225 227013272))) (.spC (.lf 293601295 317384320) (.lf 293601295 317384320))) (.spT (.spC (.spT (.lf 197482727 197482727) (.lf 211136667 224873806)) (.spT (.lf 195872763 195872763) (.lf 209697566 223023533))) (.spC (.lf 288490247 311204634) (.lf 288490247 311204634))))) (.spC (.spC (.spT (.spC (.spT (.lf 194469681 194469681) (.lf 207979001 221218165)) (.spT (.lf 193249730 193249730) (.lf 206766295 220207577))) (.spC (.lf 284942559 305728700) (.lf 284942559 305728700))) (.spT (.spC (.spT (.lf 192192733 192192733) (.lf 205558295 219126895)) (.spT (.lf 191281441 191281441) (.lf 204359704 218028187))) (.spC (.lf 282577499 303557849) (.lf 282577499 303557849)))) (.spC (.spT (.spC (.spT (.lf 190501023 190501023) (.lf 203418449 217222090)) (.spT (.lf 189838660 189838660) (.lf 202722151 216525792))) (.spC (.lf 280110686 301061512) (.lf 280110686 301061512))) (.spT (.spC (.spT (.lf 189283216 189283216) (.lf 202330072 215846209)) (.spT (.lf 188824974 188824974) (.lf 201934510 215153975))) (.spC (.lf 278475799 299639472) (.lf 278475799 299639472)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B0d_sub_103_p0 c4_B0d_sub_103_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B0d_sub_103_p2 c4_B0d_sub_103_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B0d_sub_103_p4 c4_B0d_sub_103_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B0d_sub_103_p6 c4_B0d_sub_103_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56486143 56486143) (.lf 60085849 63050010)) (.spT (.lf 56342533 56342533) (.lf 59909730 62873891))) (.lf 82041343 82041343)) (.spT (.spC (.spT (.lf 56202968 56202968) (.lf 59763823 62730647)) (.spT (.lf 56067332 56067332) (.lf 59646982 62613807))) (.lf 81692759 81692759))) (.spC (.spT (.spC (.spT (.lf 55935508 55935508) (.lf 59521301 62519471)) (.spT (.lf 55807389 55807389) (.lf 59347516 62345686))) (.lf 81365014 81365014)) (.spT (.spC (.spT (.lf 55682870 55682870) (.lf 59212181 62213423)) (.spT (.lf 55561848 55561848) (.lf 59096306 62097548))) (.lf 81056927 81056927)))) (.spC (.spC (.spT (.spC (.spT (.lf 55444228 55444228) (.lf 58982386 61951419)) (.spT (.lf 55329915 55329915) (.lf 58866961 61835994))) (.lf 80767410 80767410)) (.spT (.spC (.spT (.lf 55218820 55218820) (.lf 58752421 61689903)) (.spT (.lf 55110855 55110855) (.lf 58666147 61574871))) (.lf 80495454 80495454))) (.spC (.spT (.spC (.spT (.lf 55005937 55005937) (.lf 58551914 61457689)) (.spT (.lf 54903987 54903987) (.lf 58437219 61342994))) (.lf 80240125 80240125)) (.spT (.spC (.spT (.lf 54804925 54804925) (.lf 58380709 61221554)) (.spT (.lf 54708677 54708677) (.lf 58266349 61107194))) (.lf 80000555 80000555))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 54615171 54615171) (.lf 58213962 61023183)) (.spT (.lf 54524338 54524338) (.lf 58099928 60909150))) (.lf 79775937 79775937)) (.spT (.spC (.spT (.lf 54436109 54436109) (.lf 58006276 60821261)) (.spT (.lf 54350421 54350421) (.lf 57921389 60708078))) (.lf 79565521 79565521))) (.spC (.spT (.spC (.spT (.lf 54267210 54267210) (.lf 57864659 60619730)) (.spT (.lf 54186415 54186415) (.lf 57779979 60535050))) (.lf 79368607 79368607)) (.spT (.spC (.spT (.lf 54107979 54107979) (.lf 57723636 60446844)) (.spT (.lf 54031844 54031844) (.lf 57639121 60334158))) (.lf 79184544 79184544)))) (.spC (.spC (.spT (.spC (.spT (.lf 53957955 53957955) (.lf 57582252 60273486)) (.spT (.lf 53886261 53886261) (.lf 57497945 60161076))) (.lf 79012720 79012720)) (.spT (.spC (.spT (.lf 53816709 53816709) (.lf 57441849 60096574)) (.spT (.lf 53749250 53749250) (.lf 57385754 60040479))) (.lf 78852568 78852568))) (.spC (.spT (.spC (.spT (.lf 53683836 53683836) (.lf 57329836 59957670)) (.spT (.lf 53620420 53620420) (.lf 57273849 59873691))) (.lf 78703552 78703552)) (.spT (.spC (.spT (.lf 53558958 53558958) (.lf 57189993 59813881)) (.spT (.lf 53499406 53499406) (.lf 57134089 59730025))) (.lf 78565174 78565174)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 114257131 114257131) (.lf 121905910 128832924)) (.spT (.lf 113100749 113100749) (.lf 120602737 127411281))) (.spC (.lf 163606359 174547233) (.lf 163606359 174547233))) (.spT (.spC (.spT (.lf 112023443 112023443) (.lf 119546836 126228950)) (.spT (.lf 111018643 111018643) (.lf 118499201 125064911))) (.spC (.lf 160752759 171378724) (.lf 160752759 171378724)))) (.spC (.spT (.spC (.spT (.lf 110080488 110080488) (.lf 117697313 124089075)) (.spT (.lf 109203741 109203741) (.lf 116779595 123056642))) (.spC (.lf 158419990 168468941) (.lf 158419990 168468941))) (.spT (.spC (.spT (.lf 108383701 108383701) (.lf 116018630 122050274)) (.spT (.lf 107616140 107616140) (.lf 115173834 121205478))) (.spC (.lf 156270882 166023260) (.lf 156270882 166023260))))) (.spC (.spC (.spT (.spC (.spT (.lf 106897243 106897243) (.lf 114354014 120370623)) (.spT (.lf 106223562 106223562) (.lf 113742198 119591948))) (.spC (.lf 154328400 163797015) (.lf 154328400 163797015))) (.spT (.spC (.spT (.lf 105591968 105591968) (.lf 113022706 118892354)) (.spT (.lf 104999619 104999619) (.lf 112472450 118342097))) (.spC (.lf 152680232 161995957) (.lf 152680232 161995957)))) (.spC (.spT (.spC (.spT (.lf 104443926 104443926) (.lf 111815298 117674393)) (.spT (.lf 103922526 103922526) (.lf 111270389 117183975))) (.spC (.lf 151196389 160491925) (.lf 151196389 160491925))) (.spT (.spC (.spT (.lf 103433258 103433258) (.lf 110728658 116655119)) (.spT (.lf 102974141 102974141) (.lf 110189045 116115505))) (.spC (.lf 149727036 159002581) (.lf 149727036 159002581)))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 102543357 102543357) (.lf 109685864 115632895)) (.spT (.lf 102139234 102139234) (.lf 109364519 115365107))) (.spC (.lf 149112119 157931266) (.lf 149112119 157931266))) (.spT (.spC (.spT (.lf 101760231 101760231) (.lf 108833107 114800413)) (.spT (.lf 101404926 101404926) (.lf 108514260 114481566))) (.lf 147952842 156823075))) (.spC (.spT (.spC (.spT (.lf 101072007 101072007) (.lf 108166465 114237474)) (.spT (.lf 100760257 100760257) (.lf 107742283 113813292))) (.lf 146946060 155867651)) (.spT (.spC (.spT (.lf 100468548 100468548) (.lf 107408728 113517984)) (.spT (.lf 100195836 100195836) (.lf 107146500 113150864))) (.lf 146511445 155485636)))) (.spC (.spC (.spT (.spC (.spT (.lf 99941147 99941147) (.lf 106963461 112879886)) (.spT (.lf 99703576 99703576) (.lf 106753523 112564979))) (.lf 145454360 154297399)) (.spT (.spC (.spT (.lf 99482282 99482282) (.lf 106526116 112335399)) (.spT (.lf 99276477 99276477) (.lf 106317854 112023006))) (.lf 144958171 153611624))) (.spC (.spT (.spC (.spT (.lf 99085427 99085427) (.lf 106162697 111863253)) (.spT (.lf 98908445 98908445) (.lf 105955145 111603813))) (.lf 144463638 153050549)) (.spT (.spC (.spT (.lf 98744889 98744889) (.lf 105851977 111414256)) (.spT (.lf 98594157 98594157) (.lf 105748403 111258896))) (.lf 144181757 152521188)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 213537120 213537120) (.lf 227322744 244227125)) (.spT (.lf 209844441 209844441) (.lf 223373121 239838655))) (.spC (.lf 307908055 336254965) (.lf 305502523 332646668))) (.spT (.spC (.spT (.lf 206645007 206645007) (.lf 220336705 236012547)) (.spT (.lf 203864066 203864066) (.lf 217347641 232596474))) (.spC (.lf 299602250 325984949) (.lf 297846768 323059146)))) (.spC (.spT (.spC (.spT (.lf 201441348 201441348) (.lf 214981892 229733237)) (.spT (.lf 199327720 199327720) (.lf 212994225 227013272))) (.spC (.lf 293601295 317384320) (.lf 293601295 317384320))) (.spT (.spC (.spT (.lf 197482727 197482727) (.lf 211136667 224873806)) (.spT (.lf 195872763 195872763) (.lf 209697566 223023533))) (.spC (.lf 288490247 311204634) (.lf 288490247 311204634))))) (.spC (.spC (.spT (.spC (.spT (.lf 194469681 194469681) (.lf 207979001 221218165)) (.spT (.lf 193249730 193249730) (.lf 206766295 220207577))) (.spC (.lf 284942559 305728700) (.lf 284942559 305728700))) (.spT (.spC (.spT (.lf 192192733 192192733) (.lf 205558295 219126895)) (.spT (.lf 191281441 191281441) (.lf 204359704 218028187))) (.spC (.lf 282577499 303557849) (.lf 282577499 303557849)))) (.spC (.spT (.spC (.spT (.lf 190501023 190501023) (.lf 203418449 217222090)) (.spT (.lf 189838660 189838660) (.lf 202722151 216525792))) (.spC (.lf 280110686 301061512) (.lf 280110686 301061512))) (.spT (.spC (.spT (.lf 189283216 189283216) (.lf 202330072 215846209)) (.spT (.lf 188824974 188824974) (.lf 201934510 215153975))) (.spC (.lf 278475799 299639472) (.lf 278475799 299639472)))))) = true) :=
  ⟨c4_B0d_sub_101, c4_B0d_sub_102, c4_B0d_sub_103⟩
