-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P06_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:45:17.643457+00:00
-- url     : https://prove2.me/submissions/2bc12706-d136-43f7-aa1e-9b9644ecfffa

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

private theorem c4_B1b_sub_111_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37717705 37717705) (.lf 41167247 44093682)) (.spT (.lf 37676792 37676792) (.lf 41127064 44053499))) (.spC (.spT (.lf 37636834 37636834) (.lf 41107002 44013365)) (.spT (.lf 37597813 37597813) (.lf 41066878 43973242)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_111_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37559714 37559714) (.lf 41046856 43933196)) (.spT (.lf 37522523 37522523) (.lf 41006790 43873098))) (.spC (.spT (.lf 37486223 37486223) (.lf 40986758 43833062)) (.spT (.lf 37450801 37450801) (.lf 40966754 43793055)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_111_p2 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37416242 37416242) (.lf 40926669 43752951)) (.spT (.lf 37382533 37382533) (.lf 40906686 43712983))) (.spC (.spT (.lf 37349659 37349659) (.lf 40886741 43693038)) (.spT (.lf 37317609 37317609) (.lf 40866777 43653110)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_111_p3 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37286368 37286368) (.lf 40846822 43613230)) (.spT (.lf 37255924 37255924) (.lf 40826887 43573360))) (.spC (.spT (.lf 37226265 37226265) (.lf 40806952 43553435)) (.spT (.lf 37197379 37197379) (.lf 40787037 43513604)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_111_p4 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37169255 37169255) (.lf 40767391 43474100)) (.spT (.lf 37141879 37141879) (.lf 40747495 43454204))) (.spC (.spT (.lf 37115243 37115243) (.lf 40727599 43414421)) (.spT (.lf 37089333 37089333) (.lf 40707722 43394544)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_111_p5 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37064140 37064140) (.lf 40687865 43354829)) (.spT (.lf 37039654 37039654) (.lf 40667997 43334962))) (.spC (.spT (.lf 37015863 37015863) (.lf 40667997 43315105)) (.spT (.lf 36992758 36992758) (.lf 47278416 47278416)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_111_p6 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36970330 36970330) (.lf 47262433 47262433)) (.spT (.lf 36948567 36948567) (.lf 47247215 47247215))) (.spC (.spT (.lf 36927462 36927462) (.lf 47232752 47232752)) (.spT (.lf 36907005 36907005) (.lf 47219034 47219034)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_111_p7 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36887186 36887186) (.lf 47206051 47206051)) (.spT (.lf 36867998 36867998) (.lf 47193792 47193792))) (.spC (.spT (.lf 36849431 36849431) (.lf 47182248 47182248)) (.spT (.lf 36831477 36831477) (.lf 47171410 47171410)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_111 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 37717705 37717705) (.lf 41167247 44093682)) (.spT (.lf 37676792 37676792) (.lf 41127064 44053499))) (.spC (.spT (.lf 37636834 37636834) (.lf 41107002 44013365)) (.spT (.lf 37597813 37597813) (.lf 41066878 43973242)))) (.spC (.spC (.spT (.lf 37559714 37559714) (.lf 41046856 43933196)) (.spT (.lf 37522523 37522523) (.lf 41006790 43873098))) (.spC (.spT (.lf 37486223 37486223) (.lf 40986758 43833062)) (.spT (.lf 37450801 37450801) (.lf 40966754 43793055))))) (.spC (.spC (.spC (.spT (.lf 37416242 37416242) (.lf 40926669 43752951)) (.spT (.lf 37382533 37382533) (.lf 40906686 43712983))) (.spC (.spT (.lf 37349659 37349659) (.lf 40886741 43693038)) (.spT (.lf 37317609 37317609) (.lf 40866777 43653110)))) (.spC (.spC (.spT (.lf 37286368 37286368) (.lf 40846822 43613230)) (.spT (.lf 37255924 37255924) (.lf 40826887 43573360))) (.spC (.spT (.lf 37226265 37226265) (.lf 40806952 43553435)) (.spT (.lf 37197379 37197379) (.lf 40787037 43513604)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37169255 37169255) (.lf 40767391 43474100)) (.spT (.lf 37141879 37141879) (.lf 40747495 43454204))) (.spC (.spT (.lf 37115243 37115243) (.lf 40727599 43414421)) (.spT (.lf 37089333 37089333) (.lf 40707722 43394544)))) (.spC (.spC (.spT (.lf 37064140 37064140) (.lf 40687865 43354829)) (.spT (.lf 37039654 37039654) (.lf 40667997 43334962))) (.spC (.spT (.lf 37015863 37015863) (.lf 40667997 43315105)) (.spT (.lf 36992758 36992758) (.lf 47278416 47278416))))) (.spC (.spC (.spC (.spT (.lf 36970330 36970330) (.lf 47262433 47262433)) (.spT (.lf 36948567 36948567) (.lf 47247215 47247215))) (.spC (.spT (.lf 36927462 36927462) (.lf 47232752 47232752)) (.spT (.lf 36907005 36907005) (.lf 47219034 47219034)))) (.spC (.spC (.spT (.lf 36887186 36887186) (.lf 47206051 47206051)) (.spT (.lf 36867998 36867998) (.lf 47193792 47193792))) (.spC (.spT (.lf 36849431 36849431) (.lf 47182248 47182248)) (.spT (.lf 36831477 36831477) (.lf 47171410 47171410))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) c4_B1b_sub_111_p0 c4_B1b_sub_111_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B1b_sub_111_p2 c4_B1b_sub_111_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B1b_sub_111_p4 c4_B1b_sub_111_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B1b_sub_111_p6 c4_B1b_sub_111_p7)))

private theorem c4_B1b_sub_112_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 62176758 67218425) (.lf 85223054 85223054)) (.spT (.lf 61775908 67029340) (.lf 85042722 85042722))) (.spC (.spT (.lf 61685446 66870427) (.lf 84873596 84873596)) (.spT (.lf 61565142 66682079) (.lf 84715204 84715204)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_112_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61474385 66522672) (.lf 84567106 84567106)) (.spT (.lf 61384423 66364457) (.lf 84428884 84428884))) (.spC (.spT (.lf 61294636 66241321) (.lf 84300147 84300147)) (.spT (.lf 61204936 66083569) (.lf 84180523 84180523)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_112_p2 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61117604 65962630) (.lf 84069663 84069663)) (.spT (.lf 61057948 65834680) (.lf 83967235 83967235))) (.spC (.spT (.lf 60998409 65741481) (.lf 83872925 83872925)) (.spT (.lf 60938869 65613781) (.lf 83786439 83786439)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_112_p3 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.lf 60879286 65520522) (.lf 83707494 83707494)) (.spT (.lf 60849559 65422331) (.lf 83635825 83635825))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_112_p4 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.lf 60790194 65329388) (.lf 83571179 83571179)) (.spT (.spC (.lf 60760511 65265724) (.lf 60760511 65265724)) (.lf 83513316 83513316))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_112_p5 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 60732128 65169878) (.lf 60732128 65169878)) (.lf 83462009 83462009)) (.spT (.spC (.lf 60702474 65106275) (.lf 60702474 65106275)) (.lf 83417042 83417042))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_112_p6 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 60702474 65037607) (.lf 60702474 65037607)) (.lf 83378209 83378209)) (.spT (.spC (.lf 60672848 64974067) (.lf 60672848 64974067)) (.lf 83345314 83345314))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_112_p7 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60398339 64631007) (.lf 83318172 83318172)) (.spT (.lf 60368863 64601932) (.lf 83296604 83296604))) (.spC (.spT (.lf 60368863 64533331) (.lf 83280443 83280443)) (.spT (.lf 60368863 64499030) (.lf 83269528 83269528)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_112_p8 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 60368805 64464740) (.lf 60368805 64464740)) (.lf 83263704 83263704)) (.spT (.spC (.lf 60368805 64430439) (.lf 60368805 64430439)) (.lf 83262826 83262826))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_112_p9 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 60398282 64390913) (.lf 60398282 64390913)) (.lf 83266754 83266754)) (.spT (.spC (.lf 60398282 64356596) (.lf 60398282 64356596)) (.lf 83275354 83275354))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_112_p10 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 60427802 64351346) (.lf 60427802 64351346)) (.lf 83288499 83288499)) (.spT (.spC (.lf 60427802 64317012) (.spT (.lf 57531063 57531063) (.lf 60427802 64405530))) (.lf 83306067 83306067))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_112_p11 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57524915 57524915) (.lf 60427788 64400342)) (.spT (.lf 57519586 57519586) (.lf 60457308 64400342))) (.lf 83327942 83327942)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_112_p12 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57515065 57515065) (.lf 60427773 64365615)) (.spT (.lf 57511342 57511342) (.lf 60457308 64365615))) (.lf 83354013 83354013)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_112 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 62176758 67218425) (.lf 85223054 85223054)) (.spT (.lf 61775908 67029340) (.lf 85042722 85042722))) (.spC (.spT (.lf 61685446 66870427) (.lf 84873596 84873596)) (.spT (.lf 61565142 66682079) (.lf 84715204 84715204)))) (.spC (.spC (.spT (.lf 61474385 66522672) (.lf 84567106 84567106)) (.spT (.lf 61384423 66364457) (.lf 84428884 84428884))) (.spC (.spT (.lf 61294636 66241321) (.lf 84300147 84300147)) (.spT (.lf 61204936 66083569) (.lf 84180523 84180523))))) (.spC (.spC (.spC (.spT (.lf 61117604 65962630) (.lf 84069663 84069663)) (.spT (.lf 61057948 65834680) (.lf 83967235 83967235))) (.spC (.spT (.lf 60998409 65741481) (.lf 83872925 83872925)) (.spT (.lf 60938869 65613781) (.lf 83786439 83786439)))) (.spC (.spC (.spT (.lf 60879286 65520522) (.lf 83707494 83707494)) (.spT (.lf 60849559 65422331) (.lf 83635825 83635825))) (.spC (.spT (.lf 60790194 65329388) (.lf 83571179 83571179)) (.spT (.spC (.lf 60760511 65265724) (.lf 60760511 65265724)) (.lf 83513316 83513316)))))) (.spC (.spC (.spC (.spC (.spT (.spC (.lf 60732128 65169878) (.lf 60732128 65169878)) (.lf 83462009 83462009)) (.spT (.spC (.lf 60702474 65106275) (.lf 60702474 65106275)) (.lf 83417042 83417042))) (.spC (.spT (.spC (.lf 60702474 65037607) (.lf 60702474 65037607)) (.lf 83378209 83378209)) (.spT (.spC (.lf 60672848 64974067) (.lf 60672848 64974067)) (.lf 83345314 83345314)))) (.spC (.spC (.spT (.lf 60398339 64631007) (.lf 83318172 83318172)) (.spT (.lf 60368863 64601932) (.lf 83296604 83296604))) (.spC (.spT (.lf 60368863 64533331) (.lf 83280443 83280443)) (.spT (.lf 60368863 64499030) (.lf 83269528 83269528))))) (.spC (.spC (.spC (.spT (.spC (.lf 60368805 64464740) (.lf 60368805 64464740)) (.lf 83263704 83263704)) (.spT (.spC (.lf 60368805 64430439) (.lf 60368805 64430439)) (.lf 83262826 83262826))) (.spC (.spT (.spC (.lf 60398282 64390913) (.lf 60398282 64390913)) (.lf 83266754 83266754)) (.spT (.spC (.lf 60398282 64356596) (.lf 60398282 64356596)) (.lf 83275354 83275354)))) (.spC (.spC (.spT (.spC (.lf 60427802 64351346) (.lf 60427802 64351346)) (.lf 83288499 83288499)) (.spT (.spC (.lf 60427802 64317012) (.spT (.lf 57531063 57531063) (.lf 60427802 64405530))) (.lf 83306067 83306067))) (.spC (.spT (.spC (.spT (.lf 57524915 57524915) (.lf 60427788 64400342)) (.spT (.lf 57519586 57519586) (.lf 60457308 64400342))) (.lf 83327942 83327942)) (.spT (.spC (.spT (.lf 57515065 57515065) (.lf 60427773 64365615)) (.spT (.lf 57511342 57511342) (.lf 60457308 64365615))) (.lf 83354013 83354013))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B1b_sub_112_p0 c4_B1b_sub_112_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B1b_sub_112_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) c4_B1b_sub_112_p3 c4_B1b_sub_112_p4))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) c4_B1b_sub_112_p5 c4_B1b_sub_112_p6) c4_B1b_sub_112_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B1b_sub_112_p8 c4_B1b_sub_112_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B1b_sub_112_p10 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) c4_B1b_sub_112_p11 c4_B1b_sub_112_p12)))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 37717705 37717705) (.lf 41167247 44093682)) (.spT (.lf 37676792 37676792) (.lf 41127064 44053499))) (.spC (.spT (.lf 37636834 37636834) (.lf 41107002 44013365)) (.spT (.lf 37597813 37597813) (.lf 41066878 43973242)))) (.spC (.spC (.spT (.lf 37559714 37559714) (.lf 41046856 43933196)) (.spT (.lf 37522523 37522523) (.lf 41006790 43873098))) (.spC (.spT (.lf 37486223 37486223) (.lf 40986758 43833062)) (.spT (.lf 37450801 37450801) (.lf 40966754 43793055))))) (.spC (.spC (.spC (.spT (.lf 37416242 37416242) (.lf 40926669 43752951)) (.spT (.lf 37382533 37382533) (.lf 40906686 43712983))) (.spC (.spT (.lf 37349659 37349659) (.lf 40886741 43693038)) (.spT (.lf 37317609 37317609) (.lf 40866777 43653110)))) (.spC (.spC (.spT (.lf 37286368 37286368) (.lf 40846822 43613230)) (.spT (.lf 37255924 37255924) (.lf 40826887 43573360))) (.spC (.spT (.lf 37226265 37226265) (.lf 40806952 43553435)) (.spT (.lf 37197379 37197379) (.lf 40787037 43513604)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37169255 37169255) (.lf 40767391 43474100)) (.spT (.lf 37141879 37141879) (.lf 40747495 43454204))) (.spC (.spT (.lf 37115243 37115243) (.lf 40727599 43414421)) (.spT (.lf 37089333 37089333) (.lf 40707722 43394544)))) (.spC (.spC (.spT (.lf 37064140 37064140) (.lf 40687865 43354829)) (.spT (.lf 37039654 37039654) (.lf 40667997 43334962))) (.spC (.spT (.lf 37015863 37015863) (.lf 40667997 43315105)) (.spT (.lf 36992758 36992758) (.lf 47278416 47278416))))) (.spC (.spC (.spC (.spT (.lf 36970330 36970330) (.lf 47262433 47262433)) (.spT (.lf 36948567 36948567) (.lf 47247215 47247215))) (.spC (.spT (.lf 36927462 36927462) (.lf 47232752 47232752)) (.spT (.lf 36907005 36907005) (.lf 47219034 47219034)))) (.spC (.spC (.spT (.lf 36887186 36887186) (.lf 47206051 47206051)) (.spT (.lf 36867998 36867998) (.lf 47193792 47193792))) (.spC (.spT (.lf 36849431 36849431) (.lf 47182248 47182248)) (.spT (.lf 36831477 36831477) (.lf 47171410 47171410))))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 62176758 67218425) (.lf 85223054 85223054)) (.spT (.lf 61775908 67029340) (.lf 85042722 85042722))) (.spC (.spT (.lf 61685446 66870427) (.lf 84873596 84873596)) (.spT (.lf 61565142 66682079) (.lf 84715204 84715204)))) (.spC (.spC (.spT (.lf 61474385 66522672) (.lf 84567106 84567106)) (.spT (.lf 61384423 66364457) (.lf 84428884 84428884))) (.spC (.spT (.lf 61294636 66241321) (.lf 84300147 84300147)) (.spT (.lf 61204936 66083569) (.lf 84180523 84180523))))) (.spC (.spC (.spC (.spT (.lf 61117604 65962630) (.lf 84069663 84069663)) (.spT (.lf 61057948 65834680) (.lf 83967235 83967235))) (.spC (.spT (.lf 60998409 65741481) (.lf 83872925 83872925)) (.spT (.lf 60938869 65613781) (.lf 83786439 83786439)))) (.spC (.spC (.spT (.lf 60879286 65520522) (.lf 83707494 83707494)) (.spT (.lf 60849559 65422331) (.lf 83635825 83635825))) (.spC (.spT (.lf 60790194 65329388) (.lf 83571179 83571179)) (.spT (.spC (.lf 60760511 65265724) (.lf 60760511 65265724)) (.lf 83513316 83513316)))))) (.spC (.spC (.spC (.spC (.spT (.spC (.lf 60732128 65169878) (.lf 60732128 65169878)) (.lf 83462009 83462009)) (.spT (.spC (.lf 60702474 65106275) (.lf 60702474 65106275)) (.lf 83417042 83417042))) (.spC (.spT (.spC (.lf 60702474 65037607) (.lf 60702474 65037607)) (.lf 83378209 83378209)) (.spT (.spC (.lf 60672848 64974067) (.lf 60672848 64974067)) (.lf 83345314 83345314)))) (.spC (.spC (.spT (.lf 60398339 64631007) (.lf 83318172 83318172)) (.spT (.lf 60368863 64601932) (.lf 83296604 83296604))) (.spC (.spT (.lf 60368863 64533331) (.lf 83280443 83280443)) (.spT (.lf 60368863 64499030) (.lf 83269528 83269528))))) (.spC (.spC (.spC (.spT (.spC (.lf 60368805 64464740) (.lf 60368805 64464740)) (.lf 83263704 83263704)) (.spT (.spC (.lf 60368805 64430439) (.lf 60368805 64430439)) (.lf 83262826 83262826))) (.spC (.spT (.spC (.lf 60398282 64390913) (.lf 60398282 64390913)) (.lf 83266754 83266754)) (.spT (.spC (.lf 60398282 64356596) (.lf 60398282 64356596)) (.lf 83275354 83275354)))) (.spC (.spC (.spT (.spC (.lf 60427802 64351346) (.lf 60427802 64351346)) (.lf 83288499 83288499)) (.spT (.spC (.lf 60427802 64317012) (.spT (.lf 57531063 57531063) (.lf 60427802 64405530))) (.lf 83306067 83306067))) (.spC (.spT (.spC (.spT (.lf 57524915 57524915) (.lf 60427788 64400342)) (.spT (.lf 57519586 57519586) (.lf 60457308 64400342))) (.lf 83327942 83327942)) (.spT (.spC (.spT (.lf 57515065 57515065) (.lf 60427773 64365615)) (.spT (.lf 57511342 57511342) (.lf 60457308 64365615))) (.lf 83354013 83354013))))))) = true) :=
  ⟨c4_B1b_sub_111, c4_B1b_sub_112⟩
