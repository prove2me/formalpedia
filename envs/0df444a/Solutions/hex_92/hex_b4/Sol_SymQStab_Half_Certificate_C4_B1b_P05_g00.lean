-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P05_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:46:08.748316+00:00
-- url     : https://prove2.me/submissions/eda9b546-a06a-4efc-8d3d-4210024b8376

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_90_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 59385718 65027902) (.lf 59385718 65027902)) (.lf 83264933 83264933)) (.spT (.spC (.lf 59096313 64710019) (.lf 59096313 64710019)) (.lf 82911151 82911151))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_90_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 58866309 64417028) (.lf 58808822 64388285)) (.lf 82578518 82578518)) (.spT (.spC (.lf 58694185 64114211) (.lf 58579548 64085551)) (.lf 82265836 82265836))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_90_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 58332948 63857172) (.spT (.lf 56155123 56155123) (.lf 58389914 63800206))) (.lf 81972001 81972001)) (.spT (.spC (.lf 58162217 63589382) (.spT (.lf 55932796 55932796) (.lf 58162217 63532583))) (.lf 81695989 81695989))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_90_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 57964000 63361361) (.spT (.lf 55722842 55722842) (.lf 57992303 63276453))) (.lf 81436852 81436852)) (.spT (.spC (.lf 57822694 62991189) (.spT (.lf 55524620 55524620) (.lf 57794460 63047657))) (.lf 81193709 81193709))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_90_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55429720 55429720) (.lf 57710934 62930241)) (.spT (.lf 55337531 55337531) (.lf 57654631 62817635))) (.lf 80965741 80965741)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_90_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55247987 55247987) (.lf 57570176 62726025)) (.spT (.lf 55161021 55161021) (.lf 57485927 62613693))) (.lf 80752187 80752187)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_90_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55076568 55076568) (.lf 57429966 62522412)) (.spT (.lf 54994569 54994569) (.lf 57345922 62410354))) (.lf 80552336 80552336)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_90_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54914962 54914962) (.lf 57289947 62318788)) (.spT (.lf 54837692 54837692) (.lf 57206067 62206949))) (.lf 80365527 80365527)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_90_p8 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54762702 54762702) (.lf 57150255 62115486)) (.spT (.lf 54689938 54689938) (.lf 57094444 62031770))) (.lf 80191141 80191141)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_90_p9 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54619349 54619349) (.lf 57038742 61940616)) (.spT (.lf 54550883 54550883) (.lf 56983040 61857063))) (.lf 80028600 80028600)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_90_p10 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54484494 54484494) (.lf 56899718 61766106)) (.spT (.lf 54420132 54420132) (.lf 56871921 61710513))) (.lf 79877362 79877362)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_90_p11 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54357753 54357753) (.lf 56805636 61595874)) (.spT (.lf 54297313 54297313) (.lf 56750378 61540615))) (.lf 79736920 79736920)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_90 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 59385718 65027902) (.lf 59385718 65027902)) (.lf 83264933 83264933)) (.spT (.spC (.lf 59096313 64710019) (.lf 59096313 64710019)) (.lf 82911151 82911151))) (.spC (.spT (.spC (.lf 58866309 64417028) (.lf 58808822 64388285)) (.lf 82578518 82578518)) (.spT (.spC (.lf 58694185 64114211) (.lf 58579548 64085551)) (.lf 82265836 82265836)))) (.spC (.spC (.spT (.spC (.lf 58332948 63857172) (.spT (.lf 56155123 56155123) (.lf 58389914 63800206))) (.lf 81972001 81972001)) (.spT (.spC (.lf 58162217 63589382) (.spT (.lf 55932796 55932796) (.lf 58162217 63532583))) (.lf 81695989 81695989))) (.spC (.spT (.spC (.lf 57964000 63361361) (.spT (.lf 55722842 55722842) (.lf 57992303 63276453))) (.lf 81436852 81436852)) (.spT (.spC (.lf 57822694 62991189) (.spT (.lf 55524620 55524620) (.lf 57794460 63047657))) (.lf 81193709 81193709))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 55429720 55429720) (.lf 57710934 62930241)) (.spT (.lf 55337531 55337531) (.lf 57654631 62817635))) (.lf 80965741 80965741)) (.spT (.spC (.spT (.lf 55247987 55247987) (.lf 57570176 62726025)) (.spT (.lf 55161021 55161021) (.lf 57485927 62613693))) (.lf 80752187 80752187))) (.spC (.spT (.spC (.spT (.lf 55076568 55076568) (.lf 57429966 62522412)) (.spT (.lf 54994569 54994569) (.lf 57345922 62410354))) (.lf 80552336 80552336)) (.spT (.spC (.spT (.lf 54914962 54914962) (.lf 57289947 62318788)) (.spT (.lf 54837692 54837692) (.lf 57206067 62206949))) (.lf 80365527 80365527)))) (.spC (.spC (.spT (.spC (.spT (.lf 54762702 54762702) (.lf 57150255 62115486)) (.spT (.lf 54689938 54689938) (.lf 57094444 62031770))) (.lf 80191141 80191141)) (.spT (.spC (.spT (.lf 54619349 54619349) (.lf 57038742 61940616)) (.spT (.lf 54550883 54550883) (.lf 56983040 61857063))) (.lf 80028600 80028600))) (.spC (.spT (.spC (.spT (.lf 54484494 54484494) (.lf 56899718 61766106)) (.spT (.lf 54420132 54420132) (.lf 56871921 61710513))) (.lf 79877362 79877362)) (.spT (.spC (.spT (.lf 54357753 54357753) (.lf 56805636 61595874)) (.spT (.lf 54297313 54297313) (.lf 56750378 61540615))) (.lf 79736920 79736920)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) c4_B1b_sub_90_p0 c4_B1b_sub_90_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) c4_B1b_sub_90_p2 c4_B1b_sub_90_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) c4_B1b_sub_90_p4 c4_B1b_sub_90_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) c4_B1b_sub_90_p6 c4_B1b_sub_90_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) c4_B1b_sub_90_p8 c4_B1b_sub_90_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) c4_B1b_sub_90_p10 c4_B1b_sub_90_p11))))

private theorem c4_B1b_sub_91_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 115961198 115961198) (.lf 121422700 132869621)) (.spT (.lf 114787570 114787570) (.lf 120241545 131334120))) (.lf 163116376 179757126)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_91_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113694197 113694197) (.lf 119108250 130129297)) (.spT (.lf 112674410 112674410) (.lf 118184035 128916264))) (.lf 160276826 176319833)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_91_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111722264 111722264) (.lf 117204409 127903551)) (.spT (.lf 110832441 110832441) (.lf 116180293 126879435))) (.lf 157868062 173399900)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_91_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110000170 110000170) (.lf 115276139 126008565)) (.spT (.lf 109221161 109221161) (.lf 114435934 125112346))) (.lf 155421680 170383268)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_91_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108491543 108491543) (.lf 113668784 124390625)) (.spT (.lf 107807814 107807814) (.lf 112894775 123616616))) (.lf 161645015 161645015)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_91_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107166801 107166801) (.lf 112016199 122767883)) (.spT (.lf 106565617 106565617) (.lf 111361772 122113455))) (.lf 159883154 159883154)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_91_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106001636 106001636) (.lf 110932072 121772252)) (.spT (.lf 105472460 105472460) (.lf 110285238 121125418))) (.lf 158341288 158341288)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_91_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104975895 104975895) (.lf 109587804 120448559)) (.spT (.lf 104509930 104509930) (.lf 109105982 119966737))) (.lf 156991910 156991910)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_91_p8 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104072721 104072721) (.lf 108591820 119523169)) (.spT (.lf 103662571 103662571) (.lf 108168047 119099396))) (.lf 155811975 155811975)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_91_p9 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103277915 103277915) (.lf 107693930 118663626)) (.spT (.lf 102917312 102917312) (.lf 107378728 118295891))) (.lf 154782040 154782040)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_91_p10 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102579427 102579427) (.lf 107015805 117896399)) (.spT (.lf 102263027 102263027) (.lf 106806790 117478369))) (.lf 153885583 153885583)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_91_p11 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101966968 101966968) (.lf 106494285 117087270)) (.spT (.lf 101690188 101690188) (.lf 106286289 116723276))) (.lf 153108477 153108477)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_91_p12 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101431701 101431701) (.lf 106079480 116385971)) (.spT (.lf 101190588 101190588) (.lf 105872293 116075191))) (.lf 152438577 152438577)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_91_p13 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100965993 100965993) (.lf 105665713 115734567)) (.spT (.lf 100757118 100757118) (.lf 105562423 115527987))) (.lf 151865381 151865381)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_91_p14 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100563219 100563219) (.lf 105408995 115282562)) (.spT (.lf 100383598 100383598) (.lf 105202917 114973445))) (.lf 151379766 151379766)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_91_p15 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100217602 100217602) (.lf 105127868 114836984)) (.spT (.lf 100064622 100064622) (.lf 104974322 114581074))) (.lf 150973771 150973771)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_91 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 115961198 115961198) (.lf 121422700 132869621)) (.spT (.lf 114787570 114787570) (.lf 120241545 131334120))) (.lf 163116376 179757126)) (.spT (.spC (.spT (.lf 113694197 113694197) (.lf 119108250 130129297)) (.spT (.lf 112674410 112674410) (.lf 118184035 128916264))) (.lf 160276826 176319833))) (.spC (.spT (.spC (.spT (.lf 111722264 111722264) (.lf 117204409 127903551)) (.spT (.lf 110832441 110832441) (.lf 116180293 126879435))) (.lf 157868062 173399900)) (.spT (.spC (.spT (.lf 110000170 110000170) (.lf 115276139 126008565)) (.spT (.lf 109221161 109221161) (.lf 114435934 125112346))) (.lf 155421680 170383268)))) (.spC (.spC (.spT (.spC (.spT (.lf 108491543 108491543) (.lf 113668784 124390625)) (.spT (.lf 107807814 107807814) (.lf 112894775 123616616))) (.lf 161645015 161645015)) (.spT (.spC (.spT (.lf 107166801 107166801) (.lf 112016199 122767883)) (.spT (.lf 106565617 106565617) (.lf 111361772 122113455))) (.lf 159883154 159883154))) (.spC (.spT (.spC (.spT (.lf 106001636 106001636) (.lf 110932072 121772252)) (.spT (.lf 105472460 105472460) (.lf 110285238 121125418))) (.lf 158341288 158341288)) (.spT (.spC (.spT (.lf 104975895 104975895) (.lf 109587804 120448559)) (.spT (.lf 104509930 104509930) (.lf 109105982 119966737))) (.lf 156991910 156991910))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 104072721 104072721) (.lf 108591820 119523169)) (.spT (.lf 103662571 103662571) (.lf 108168047 119099396))) (.lf 155811975 155811975)) (.spT (.spC (.spT (.lf 103277915 103277915) (.lf 107693930 118663626)) (.spT (.lf 102917312 102917312) (.lf 107378728 118295891))) (.lf 154782040 154782040))) (.spC (.spT (.spC (.spT (.lf 102579427 102579427) (.lf 107015805 117896399)) (.spT (.lf 102263027 102263027) (.lf 106806790 117478369))) (.lf 153885583 153885583)) (.spT (.spC (.spT (.lf 101966968 101966968) (.lf 106494285 117087270)) (.spT (.lf 101690188 101690188) (.lf 106286289 116723276))) (.lf 153108477 153108477)))) (.spC (.spC (.spT (.spC (.spT (.lf 101431701 101431701) (.lf 106079480 116385971)) (.spT (.lf 101190588 101190588) (.lf 105872293 116075191))) (.lf 152438577 152438577)) (.spT (.spC (.spT (.lf 100965993 100965993) (.lf 105665713 115734567)) (.spT (.lf 100757118 100757118) (.lf 105562423 115527987))) (.lf 151865381 151865381))) (.spC (.spT (.spC (.spT (.lf 100563219 100563219) (.lf 105408995 115282562)) (.spT (.lf 100383598 100383598) (.lf 105202917 114973445))) (.lf 151379766 151379766)) (.spT (.spC (.spT (.lf 100217602 100217602) (.lf 105127868 114836984)) (.spT (.lf 100064622 100064622) (.lf 104974322 114581074))) (.lf 150973771 150973771)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) c4_B1b_sub_91_p0 c4_B1b_sub_91_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) c4_B1b_sub_91_p2 c4_B1b_sub_91_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) c4_B1b_sub_91_p4 c4_B1b_sub_91_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) c4_B1b_sub_91_p6 c4_B1b_sub_91_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) c4_B1b_sub_91_p8 c4_B1b_sub_91_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) c4_B1b_sub_91_p10 c4_B1b_sub_91_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) c4_B1b_sub_91_p12 c4_B1b_sub_91_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) c4_B1b_sub_91_p14 c4_B1b_sub_91_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 59385718 65027902) (.lf 59385718 65027902)) (.lf 83264933 83264933)) (.spT (.spC (.lf 59096313 64710019) (.lf 59096313 64710019)) (.lf 82911151 82911151))) (.spC (.spT (.spC (.lf 58866309 64417028) (.lf 58808822 64388285)) (.lf 82578518 82578518)) (.spT (.spC (.lf 58694185 64114211) (.lf 58579548 64085551)) (.lf 82265836 82265836)))) (.spC (.spC (.spT (.spC (.lf 58332948 63857172) (.spT (.lf 56155123 56155123) (.lf 58389914 63800206))) (.lf 81972001 81972001)) (.spT (.spC (.lf 58162217 63589382) (.spT (.lf 55932796 55932796) (.lf 58162217 63532583))) (.lf 81695989 81695989))) (.spC (.spT (.spC (.lf 57964000 63361361) (.spT (.lf 55722842 55722842) (.lf 57992303 63276453))) (.lf 81436852 81436852)) (.spT (.spC (.lf 57822694 62991189) (.spT (.lf 55524620 55524620) (.lf 57794460 63047657))) (.lf 81193709 81193709))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 55429720 55429720) (.lf 57710934 62930241)) (.spT (.lf 55337531 55337531) (.lf 57654631 62817635))) (.lf 80965741 80965741)) (.spT (.spC (.spT (.lf 55247987 55247987) (.lf 57570176 62726025)) (.spT (.lf 55161021 55161021) (.lf 57485927 62613693))) (.lf 80752187 80752187))) (.spC (.spT (.spC (.spT (.lf 55076568 55076568) (.lf 57429966 62522412)) (.spT (.lf 54994569 54994569) (.lf 57345922 62410354))) (.lf 80552336 80552336)) (.spT (.spC (.spT (.lf 54914962 54914962) (.lf 57289947 62318788)) (.spT (.lf 54837692 54837692) (.lf 57206067 62206949))) (.lf 80365527 80365527)))) (.spC (.spC (.spT (.spC (.spT (.lf 54762702 54762702) (.lf 57150255 62115486)) (.spT (.lf 54689938 54689938) (.lf 57094444 62031770))) (.lf 80191141 80191141)) (.spT (.spC (.spT (.lf 54619349 54619349) (.lf 57038742 61940616)) (.spT (.lf 54550883 54550883) (.lf 56983040 61857063))) (.lf 80028600 80028600))) (.spC (.spT (.spC (.spT (.lf 54484494 54484494) (.lf 56899718 61766106)) (.spT (.lf 54420132 54420132) (.lf 56871921 61710513))) (.lf 79877362 79877362)) (.spT (.spC (.spT (.lf 54357753 54357753) (.lf 56805636 61595874)) (.spT (.lf 54297313 54297313) (.lf 56750378 61540615))) (.lf 79736920 79736920)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 115961198 115961198) (.lf 121422700 132869621)) (.spT (.lf 114787570 114787570) (.lf 120241545 131334120))) (.lf 163116376 179757126)) (.spT (.spC (.spT (.lf 113694197 113694197) (.lf 119108250 130129297)) (.spT (.lf 112674410 112674410) (.lf 118184035 128916264))) (.lf 160276826 176319833))) (.spC (.spT (.spC (.spT (.lf 111722264 111722264) (.lf 117204409 127903551)) (.spT (.lf 110832441 110832441) (.lf 116180293 126879435))) (.lf 157868062 173399900)) (.spT (.spC (.spT (.lf 110000170 110000170) (.lf 115276139 126008565)) (.spT (.lf 109221161 109221161) (.lf 114435934 125112346))) (.lf 155421680 170383268)))) (.spC (.spC (.spT (.spC (.spT (.lf 108491543 108491543) (.lf 113668784 124390625)) (.spT (.lf 107807814 107807814) (.lf 112894775 123616616))) (.lf 161645015 161645015)) (.spT (.spC (.spT (.lf 107166801 107166801) (.lf 112016199 122767883)) (.spT (.lf 106565617 106565617) (.lf 111361772 122113455))) (.lf 159883154 159883154))) (.spC (.spT (.spC (.spT (.lf 106001636 106001636) (.lf 110932072 121772252)) (.spT (.lf 105472460 105472460) (.lf 110285238 121125418))) (.lf 158341288 158341288)) (.spT (.spC (.spT (.lf 104975895 104975895) (.lf 109587804 120448559)) (.spT (.lf 104509930 104509930) (.lf 109105982 119966737))) (.lf 156991910 156991910))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 104072721 104072721) (.lf 108591820 119523169)) (.spT (.lf 103662571 103662571) (.lf 108168047 119099396))) (.lf 155811975 155811975)) (.spT (.spC (.spT (.lf 103277915 103277915) (.lf 107693930 118663626)) (.spT (.lf 102917312 102917312) (.lf 107378728 118295891))) (.lf 154782040 154782040))) (.spC (.spT (.spC (.spT (.lf 102579427 102579427) (.lf 107015805 117896399)) (.spT (.lf 102263027 102263027) (.lf 106806790 117478369))) (.lf 153885583 153885583)) (.spT (.spC (.spT (.lf 101966968 101966968) (.lf 106494285 117087270)) (.spT (.lf 101690188 101690188) (.lf 106286289 116723276))) (.lf 153108477 153108477)))) (.spC (.spC (.spT (.spC (.spT (.lf 101431701 101431701) (.lf 106079480 116385971)) (.spT (.lf 101190588 101190588) (.lf 105872293 116075191))) (.lf 152438577 152438577)) (.spT (.spC (.spT (.lf 100965993 100965993) (.lf 105665713 115734567)) (.spT (.lf 100757118 100757118) (.lf 105562423 115527987))) (.lf 151865381 151865381))) (.spC (.spT (.spC (.spT (.lf 100563219 100563219) (.lf 105408995 115282562)) (.spT (.lf 100383598 100383598) (.lf 105202917 114973445))) (.lf 151379766 151379766)) (.spT (.spC (.spT (.lf 100217602 100217602) (.lf 105127868 114836984)) (.spT (.lf 100064622 100064622) (.lf 104974322 114581074))) (.lf 150973771 150973771)))))) = true) :=
  ⟨c4_B1b_sub_90, c4_B1b_sub_91⟩
