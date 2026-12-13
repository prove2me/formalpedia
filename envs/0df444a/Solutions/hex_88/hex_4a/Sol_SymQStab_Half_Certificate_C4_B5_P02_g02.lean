-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P02_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:51:31.753384+00:00
-- url     : https://prove2.me/submissions/8840fede-4a76-41d9-b361-6d1e4500f476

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

private theorem c4_B5_sub_53_p0 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11062880 14412446) (.lf 13422262 17453428)) (.spT (.lf 10999665 14323607) (.lf 13409115 17413989))) (.lf 22814039 29679247)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_53_p1 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10968600 14283488) (.lf 13371246 17365142)) (.spT (.lf 10947188 14250349) (.lf 13345143 17325988))) (.lf 22769524 29578881)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_53_p2 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10925786 14211683) (.lf 13319053 17281308)) (.spT (.lf 10909789 14177176) (.lf 13299552 17242307))) (.lf 22751082 29537309)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_53_p3 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10888525 14142724) (.lf 13273630 17201881)) (.spT (.lf 10861928 14104806) (.lf 13241208 17156490))) (.lf 22695646 29434503)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_53_p4 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10846683 14069144) (.lf 13222623 17116545)) (.spT (.lf 10825570 14010694) (.lf 13196885 17077939))) (.lf 22640208 29331437)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_53_p5 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10809705 13997141) (.lf 13177545 17034153)) (.spT (.lf 10788654 13938875) (.lf 13151883 16995660))) (.lf 22643897 29296049)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_53_p6 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10762263 13886708) (.lf 13119711 16961640)) (.spT (.lf 10726163 13851309) (.lf 13106911 16923241))) (.lf 22588506 29193541)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_53_p7 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10710464 13822048) (.lf 13087727 16889484)) (.spT (.lf 10689566 13783343) (.lf 13062190 16844794))) (.lf 22533439 29091565)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_53 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11062880 14412446) (.lf 13422262 17453428)) (.spT (.lf 10999665 14323607) (.lf 13409115 17413989))) (.lf 22814039 29679247)) (.spT (.spC (.spT (.lf 10968600 14283488) (.lf 13371246 17365142)) (.spT (.lf 10947188 14250349) (.lf 13345143 17325988))) (.lf 22769524 29578881))) (.spC (.spT (.spC (.spT (.lf 10925786 14211683) (.lf 13319053 17281308)) (.spT (.lf 10909789 14177176) (.lf 13299552 17242307))) (.lf 22751082 29537309)) (.spT (.spC (.spT (.lf 10888525 14142724) (.lf 13273630 17201881)) (.spT (.lf 10861928 14104806) (.lf 13241208 17156490))) (.lf 22695646 29434503)))) (.spC (.spC (.spT (.spC (.spT (.lf 10846683 14069144) (.lf 13222623 17116545)) (.spT (.lf 10825570 14010694) (.lf 13196885 17077939))) (.lf 22640208 29331437)) (.spT (.spC (.spT (.lf 10809705 13997141) (.lf 13177545 17034153)) (.spT (.lf 10788654 13938875) (.lf 13151883 16995660))) (.lf 22643897 29296049))) (.spC (.spT (.spC (.spT (.lf 10762263 13886708) (.lf 13119711 16961640)) (.spT (.lf 10726163 13851309) (.lf 13106911 16923241))) (.lf 22588506 29193541)) (.spT (.spC (.spT (.lf 10710464 13822048) (.lf 13087727 16889484)) (.spT (.lf 10689566 13783343) (.lf 13062190 16844794))) (.lf 22533439 29091565))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) c4_B5_sub_53_p0 c4_B5_sub_53_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) c4_B5_sub_53_p2 c4_B5_sub_53_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) c4_B5_sub_53_p4 c4_B5_sub_53_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) c4_B5_sub_53_p6 c4_B5_sub_53_p7)))

private theorem c4_B5_sub_54_p0 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10669046 13752585) (.lf 13037116 16808159)) (.spT (.lf 10627992 13718867) (.lf 13018019 16769965))) (.lf 22468222 28987656)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_54_p1 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10612441 13685044) (.lf 12998971 16731678)) (.spT (.lf 10591694 13659234) (.lf 12973558 16699911))) (.lf 22424381 28906470)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_54_p2 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10571027 13621949) (.lf 12948243 16656693)) (.spT (.lf 10550340 13589879) (.lf 12922904 16618685))) (.lf 22358727 28802175)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_54_p3 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 10540077 13561097) (.lf 10540077 13561097)) (.lf 12910334 16586957)) (.spT (.spC (.lf 10519431 13529090) (.lf 10519431 13529090)) (.lf 12885044 16549022))) (.lf 22315100 28721385)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_54_p4 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 10504066 13451593) (.lf 10504066 13451593)) (.lf 12866224 16517373)) (.spT (.spC (.lf 10488611 13430864) (.lf 10473247 13430864)) (.lf 12847294 16492133))) (.lf 22271579 28640755)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_54_p5 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 10433449 13395184) (.lf 10433449 13395184)) (.lf 12841168 16454993)) (.spT (.spC (.spT (.lf 10987692 10987692) (.lf 10442568 13386830)) (.spT (.lf 10974171 10974171) (.lf 10432360 13366415))) (.lf 12803400 16417225))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_54_p6 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 22217311 28548835) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_54_p7 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10960704 10960704) (.lf 10418544 13351259)) (.spT (.lf 10947291 10947291) (.lf 10413466 13330950))) (.lf 12797827 16380432)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_54_p8 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10933931 10933931) (.lf 10398314 13319866)) (.spT (.lf 10920623 10920623) (.lf 10393246 13299596))) (.lf 12772977 16343157)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_54_p9 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 22299937 28593880) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_54_p10 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10907368 10907368) (.lf 10378024 13284005)) (.spT (.lf 10894165 10894165) (.lf 10372967 13268832))) (.lf 12748054 16311512)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_54_p11 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10881014 10881014) (.lf 10357833 13252692)) (.spT (.lf 10867915 10867915) (.lf 10352786 13237549))) (.lf 12723253 16274310)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_54_p12 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 22256425 28513530) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_54 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10669046 13752585) (.lf 13037116 16808159)) (.spT (.lf 10627992 13718867) (.lf 13018019 16769965))) (.lf 22468222 28987656)) (.spT (.spC (.spT (.lf 10612441 13685044) (.lf 12998971 16731678)) (.spT (.lf 10591694 13659234) (.lf 12973558 16699911))) (.lf 22424381 28906470))) (.spC (.spT (.spC (.spT (.lf 10571027 13621949) (.lf 12948243 16656693)) (.spT (.lf 10550340 13589879) (.lf 12922904 16618685))) (.lf 22358727 28802175)) (.spT (.spC (.spT (.spC (.lf 10540077 13561097) (.lf 10540077 13561097)) (.lf 12910334 16586957)) (.spT (.spC (.lf 10519431 13529090) (.lf 10519431 13529090)) (.lf 12885044 16549022))) (.lf 22315100 28721385)))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 10504066 13451593) (.lf 10504066 13451593)) (.lf 12866224 16517373)) (.spT (.spC (.lf 10488611 13430864) (.lf 10473247 13430864)) (.lf 12847294 16492133))) (.lf 22271579 28640755)) (.spT (.spC (.spT (.spC (.lf 10433449 13395184) (.lf 10433449 13395184)) (.lf 12841168 16454993)) (.spT (.spC (.spT (.lf 10987692 10987692) (.lf 10442568 13386830)) (.spT (.lf 10974171 10974171) (.lf 10432360 13366415))) (.lf 12803400 16417225))) (.lf 22217311 28548835))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10960704 10960704) (.lf 10418544 13351259)) (.spT (.lf 10947291 10947291) (.lf 10413466 13330950))) (.lf 12797827 16380432)) (.spT (.spC (.spT (.lf 10933931 10933931) (.lf 10398314 13319866)) (.spT (.lf 10920623 10920623) (.lf 10393246 13299596))) (.lf 12772977 16343157))) (.lf 22299937 28593880)) (.spT (.spC (.spT (.spC (.spT (.lf 10907368 10907368) (.lf 10378024 13284005)) (.spT (.lf 10894165 10894165) (.lf 10372967 13268832))) (.lf 12748054 16311512)) (.spT (.spC (.spT (.lf 10881014 10881014) (.lf 10357833 13252692)) (.spT (.lf 10867915 10867915) (.lf 10352786 13237549))) (.lf 12723253 16274310))) (.lf 22256425 28513530))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) c4_B5_sub_54_p0 c4_B5_sub_54_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) c4_B5_sub_54_p2 c4_B5_sub_54_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) c4_B5_sub_54_p4 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B5_sub_54_p5 c4_B5_sub_54_p6)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩) (by decide +kernel) c4_B5_sub_54_p7 c4_B5_sub_54_p8) c4_B5_sub_54_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩) (by decide +kernel) c4_B5_sub_54_p10 c4_B5_sub_54_p11) c4_B5_sub_54_p12))))

private theorem c4_B5_sub_55_p0 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 44946079 59054354) (.spT (.lf 46823584 46823584) (.lf 44792455 58900729))) (.spC (.lf 44294057 58358863) (.spT (.lf 46206918 46206918) (.lf 44034521 58012816)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_55_p1 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45913244 45913244) (.lf 43779282 57778804)) (.lf 43310370 57160694)) (.spC (.lf 42636248 56276404) (.lf 42636248 56276404))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_55_p2 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44827040 44827040) (.lf 42560888 56454781)) (.spT (.lf 44575846 44575846) (.lf 42229029 56039958))) (.spC (.spT (.lf 44332154 44332154) (.lf 41983986 55795878)) (.spT (.lf 44095673 44095673) (.lf 41820624 55714197)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_55_p3 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43866127 43866127) (.lf 41410438 55139857)) (.spT (.lf 43643253 43643253) (.lf 41168272 54897691))) (.spC (.spT (.lf 43426803 43426803) (.lf 40989248 54739121)) (.spT (.lf 43216540 43216540) (.lf 40669332 54339226)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_55_p4 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43012240 43012240) (.lf 40476216 54198753)) (.spT (.lf 42813688 42813688) (.lf 40299034 54041258))) (.spC (.spT (.lf 42620681 42620681) (.lf 40121507 53882843)) (.spT (.lf 42433024 42433024) (.lf 39887335 53629156)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_55_p5 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42250532 42250532) (.lf 39655258 53357744)) (.spT (.lf 42073029 42073029) (.lf 39404519 53068430))) (.spC (.spT (.lf 41900347 41900347) (.lf 39270106 52837805)) (.spT (.lf 41732323 41732323) (.lf 39155282 52608155)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_55_p6 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41568806 41568806) (.lf 39007093 52343433)) (.spT (.lf 41409647 41409647) (.lf 38911954 52134127))) (.spC (.spT (.lf 41254706 41254706) (.lf 38779425 51925857)) (.spT (.lf 41103849 41103849) (.lf 38684842 51717772)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_55_p7 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40956947 40956947) (.lf 38590844 51510934)) (.spT (.lf 40813877 40813877) (.lf 38478005 51285257))) (.spC (.spT (.lf 40674521 40674521) (.lf 38365350 51097559)) (.spT (.lf 40538765 40538765) (.lf 38290491 50910411)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_55 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 44946079 59054354) (.spT (.lf 46823584 46823584) (.lf 44792455 58900729))) (.spC (.lf 44294057 58358863) (.spT (.lf 46206918 46206918) (.lf 44034521 58012816)))) (.spC (.spC (.spT (.lf 45913244 45913244) (.lf 43779282 57778804)) (.lf 43310370 57160694)) (.spC (.lf 42636248 56276404) (.lf 42636248 56276404)))) (.spC (.spC (.spC (.spT (.lf 44827040 44827040) (.lf 42560888 56454781)) (.spT (.lf 44575846 44575846) (.lf 42229029 56039958))) (.spC (.spT (.lf 44332154 44332154) (.lf 41983986 55795878)) (.spT (.lf 44095673 44095673) (.lf 41820624 55714197)))) (.spC (.spC (.spT (.lf 43866127 43866127) (.lf 41410438 55139857)) (.spT (.lf 43643253 43643253) (.lf 41168272 54897691))) (.spC (.spT (.lf 43426803 43426803) (.lf 40989248 54739121)) (.spT (.lf 43216540 43216540) (.lf 40669332 54339226)))))) (.spC (.spC (.spC (.spC (.spT (.lf 43012240 43012240) (.lf 40476216 54198753)) (.spT (.lf 42813688 42813688) (.lf 40299034 54041258))) (.spC (.spT (.lf 42620681 42620681) (.lf 40121507 53882843)) (.spT (.lf 42433024 42433024) (.lf 39887335 53629156)))) (.spC (.spC (.spT (.lf 42250532 42250532) (.lf 39655258 53357744)) (.spT (.lf 42073029 42073029) (.lf 39404519 53068430))) (.spC (.spT (.lf 41900347 41900347) (.lf 39270106 52837805)) (.spT (.lf 41732323 41732323) (.lf 39155282 52608155))))) (.spC (.spC (.spC (.spT (.lf 41568806 41568806) (.lf 39007093 52343433)) (.spT (.lf 41409647 41409647) (.lf 38911954 52134127))) (.spC (.spT (.lf 41254706 41254706) (.lf 38779425 51925857)) (.spT (.lf 41103849 41103849) (.lf 38684842 51717772)))) (.spC (.spC (.spT (.lf 40956947 40956947) (.lf 38590844 51510934)) (.spT (.lf 40813877 40813877) (.lf 38478005 51285257))) (.spC (.spT (.lf 40674521 40674521) (.lf 38365350 51097559)) (.spT (.lf 40538765 40538765) (.lf 38290491 50910411))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) c4_B5_sub_55_p0 c4_B5_sub_55_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) c4_B5_sub_55_p2 c4_B5_sub_55_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) c4_B5_sub_55_p4 c4_B5_sub_55_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) c4_B5_sub_55_p6 c4_B5_sub_55_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11062880 14412446) (.lf 13422262 17453428)) (.spT (.lf 10999665 14323607) (.lf 13409115 17413989))) (.lf 22814039 29679247)) (.spT (.spC (.spT (.lf 10968600 14283488) (.lf 13371246 17365142)) (.spT (.lf 10947188 14250349) (.lf 13345143 17325988))) (.lf 22769524 29578881))) (.spC (.spT (.spC (.spT (.lf 10925786 14211683) (.lf 13319053 17281308)) (.spT (.lf 10909789 14177176) (.lf 13299552 17242307))) (.lf 22751082 29537309)) (.spT (.spC (.spT (.lf 10888525 14142724) (.lf 13273630 17201881)) (.spT (.lf 10861928 14104806) (.lf 13241208 17156490))) (.lf 22695646 29434503)))) (.spC (.spC (.spT (.spC (.spT (.lf 10846683 14069144) (.lf 13222623 17116545)) (.spT (.lf 10825570 14010694) (.lf 13196885 17077939))) (.lf 22640208 29331437)) (.spT (.spC (.spT (.lf 10809705 13997141) (.lf 13177545 17034153)) (.spT (.lf 10788654 13938875) (.lf 13151883 16995660))) (.lf 22643897 29296049))) (.spC (.spT (.spC (.spT (.lf 10762263 13886708) (.lf 13119711 16961640)) (.spT (.lf 10726163 13851309) (.lf 13106911 16923241))) (.lf 22588506 29193541)) (.spT (.spC (.spT (.lf 10710464 13822048) (.lf 13087727 16889484)) (.spT (.lf 10689566 13783343) (.lf 13062190 16844794))) (.lf 22533439 29091565))))) = true) ∧
    (evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10669046 13752585) (.lf 13037116 16808159)) (.spT (.lf 10627992 13718867) (.lf 13018019 16769965))) (.lf 22468222 28987656)) (.spT (.spC (.spT (.lf 10612441 13685044) (.lf 12998971 16731678)) (.spT (.lf 10591694 13659234) (.lf 12973558 16699911))) (.lf 22424381 28906470))) (.spC (.spT (.spC (.spT (.lf 10571027 13621949) (.lf 12948243 16656693)) (.spT (.lf 10550340 13589879) (.lf 12922904 16618685))) (.lf 22358727 28802175)) (.spT (.spC (.spT (.spC (.lf 10540077 13561097) (.lf 10540077 13561097)) (.lf 12910334 16586957)) (.spT (.spC (.lf 10519431 13529090) (.lf 10519431 13529090)) (.lf 12885044 16549022))) (.lf 22315100 28721385)))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 10504066 13451593) (.lf 10504066 13451593)) (.lf 12866224 16517373)) (.spT (.spC (.lf 10488611 13430864) (.lf 10473247 13430864)) (.lf 12847294 16492133))) (.lf 22271579 28640755)) (.spT (.spC (.spT (.spC (.lf 10433449 13395184) (.lf 10433449 13395184)) (.lf 12841168 16454993)) (.spT (.spC (.spT (.lf 10987692 10987692) (.lf 10442568 13386830)) (.spT (.lf 10974171 10974171) (.lf 10432360 13366415))) (.lf 12803400 16417225))) (.lf 22217311 28548835))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10960704 10960704) (.lf 10418544 13351259)) (.spT (.lf 10947291 10947291) (.lf 10413466 13330950))) (.lf 12797827 16380432)) (.spT (.spC (.spT (.lf 10933931 10933931) (.lf 10398314 13319866)) (.spT (.lf 10920623 10920623) (.lf 10393246 13299596))) (.lf 12772977 16343157))) (.lf 22299937 28593880)) (.spT (.spC (.spT (.spC (.spT (.lf 10907368 10907368) (.lf 10378024 13284005)) (.spT (.lf 10894165 10894165) (.lf 10372967 13268832))) (.lf 12748054 16311512)) (.spT (.spC (.spT (.lf 10881014 10881014) (.lf 10357833 13252692)) (.spT (.lf 10867915 10867915) (.lf 10352786 13237549))) (.lf 12723253 16274310))) (.lf 22256425 28513530))))) = true) ∧
    (evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 44946079 59054354) (.spT (.lf 46823584 46823584) (.lf 44792455 58900729))) (.spC (.lf 44294057 58358863) (.spT (.lf 46206918 46206918) (.lf 44034521 58012816)))) (.spC (.spC (.spT (.lf 45913244 45913244) (.lf 43779282 57778804)) (.lf 43310370 57160694)) (.spC (.lf 42636248 56276404) (.lf 42636248 56276404)))) (.spC (.spC (.spC (.spT (.lf 44827040 44827040) (.lf 42560888 56454781)) (.spT (.lf 44575846 44575846) (.lf 42229029 56039958))) (.spC (.spT (.lf 44332154 44332154) (.lf 41983986 55795878)) (.spT (.lf 44095673 44095673) (.lf 41820624 55714197)))) (.spC (.spC (.spT (.lf 43866127 43866127) (.lf 41410438 55139857)) (.spT (.lf 43643253 43643253) (.lf 41168272 54897691))) (.spC (.spT (.lf 43426803 43426803) (.lf 40989248 54739121)) (.spT (.lf 43216540 43216540) (.lf 40669332 54339226)))))) (.spC (.spC (.spC (.spC (.spT (.lf 43012240 43012240) (.lf 40476216 54198753)) (.spT (.lf 42813688 42813688) (.lf 40299034 54041258))) (.spC (.spT (.lf 42620681 42620681) (.lf 40121507 53882843)) (.spT (.lf 42433024 42433024) (.lf 39887335 53629156)))) (.spC (.spC (.spT (.lf 42250532 42250532) (.lf 39655258 53357744)) (.spT (.lf 42073029 42073029) (.lf 39404519 53068430))) (.spC (.spT (.lf 41900347 41900347) (.lf 39270106 52837805)) (.spT (.lf 41732323 41732323) (.lf 39155282 52608155))))) (.spC (.spC (.spC (.spT (.lf 41568806 41568806) (.lf 39007093 52343433)) (.spT (.lf 41409647 41409647) (.lf 38911954 52134127))) (.spC (.spT (.lf 41254706 41254706) (.lf 38779425 51925857)) (.spT (.lf 41103849 41103849) (.lf 38684842 51717772)))) (.spC (.spC (.spT (.lf 40956947 40956947) (.lf 38590844 51510934)) (.spT (.lf 40813877 40813877) (.lf 38478005 51285257))) (.spC (.spT (.lf 40674521 40674521) (.lf 38365350 51097559)) (.spT (.lf 40538765 40538765) (.lf 38290491 50910411))))))) = true) :=
  ⟨c4_B5_sub_53, c4_B5_sub_54, c4_B5_sub_55⟩
