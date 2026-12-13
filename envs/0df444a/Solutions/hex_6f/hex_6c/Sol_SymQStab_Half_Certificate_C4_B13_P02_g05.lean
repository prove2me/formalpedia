-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P02_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:40:56.604143+00:00
-- url     : https://prove2.me/submissions/7e39e56d-fc1f-4fe2-ab92-5b54e8a1b5d2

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

private theorem c4_B13_sub_81_p0 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36438740 47715788) (.lf 41275741 54003889)) (.spT (.lf 36492169 47646047) (.lf 41336263 53943368))) (.spC (.spT (.lf 36545642 47576228) (.lf 41396833 53882777)) (.spT (.lf 36599202 47526539) (.lf 41457503 53842331)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_81_p1 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36652701 47476850) (.lf 41518104 53801874)) (.spT (.lf 36706444 47426992) (.lf 41578981 53761289))) (.spC (.spT (.lf 36778259 47373915) (.lf 41660329 53720606)) (.spT (.lf 36832160 47405397) (.lf 41721385 53679902)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_81_p2 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36904174 47352062) (.lf 41802959 53638835)) (.spT (.lf 36958286 47301981) (.lf 41864253 53597972))) (.spC (.spT (.lf 37030488 47269289) (.lf 41946039 53577580)) (.spT (.lf 37002712 47219061) (.lf 42007514 53536597)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_81_p3 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37075055 47186218) (.lf 42089641 53516105)) (.spT (.lf 37129417 47135793) (.lf 42151356 53474962))) (.spC (.spT (.lf 37202025 47102775) (.lf 42233784 53454340)) (.spT (.lf 37274756 47069715) (.lf 42316352 53433698)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_81_p4 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37346397 47035616) (.lf 42397683 53411831)) (.spT (.lf 37419410 47002429) (.lf 42480572 53391108))) (.spC (.spT (.lf 37409435 46886044) (.lf 42563623 53370346)) (.spT (.lf 37482571 46852563) (.lf 42646837 53349542)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_81_p5 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37555548 46985922) (.lf 42729868 53328637)) (.spT (.lf 37628935 46952654) (.lf 42813366 53307763))) (.spC (.spT (.lf 37702645 46940174) (.lf 42897231 53307732)) (.spT (.lf 37776355 46906759) (.lf 42981097 53286766)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_81_p6 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37868531 46891436) (.lf 43085973 53287010)) (.spT (.lf 37942565 46857874) (.lf 43170207 53265951))) (.spC (.spT (.lf 38016744 46845346) (.lf 43254607 53265951)) (.spT (.lf 38091068 46832793) (.lf 43339171 53265951)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_81_p7 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38183938 46817026) (.lf 43444836 53265869)) (.spT (.lf 38258553 46783200) (.lf 43529731 53244645))) (.spC (.spT (.lf 38352186 46767387) (.lf 43636265 53244645)) (.spT (.lf 38427166 46754723) (.lf 43721576 53244645)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_81 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36438740 47715788) (.lf 41275741 54003889)) (.spT (.lf 36492169 47646047) (.lf 41336263 53943368))) (.spC (.spT (.lf 36545642 47576228) (.lf 41396833 53882777)) (.spT (.lf 36599202 47526539) (.lf 41457503 53842331)))) (.spC (.spC (.spT (.lf 36652701 47476850) (.lf 41518104 53801874)) (.spT (.lf 36706444 47426992) (.lf 41578981 53761289))) (.spC (.spT (.lf 36778259 47373915) (.lf 41660329 53720606)) (.spT (.lf 36832160 47405397) (.lf 41721385 53679902))))) (.spC (.spC (.spC (.spT (.lf 36904174 47352062) (.lf 41802959 53638835)) (.spT (.lf 36958286 47301981) (.lf 41864253 53597972))) (.spC (.spT (.lf 37030488 47269289) (.lf 41946039 53577580)) (.spT (.lf 37002712 47219061) (.lf 42007514 53536597)))) (.spC (.spC (.spT (.lf 37075055 47186218) (.lf 42089641 53516105)) (.spT (.lf 37129417 47135793) (.lf 42151356 53474962))) (.spC (.spT (.lf 37202025 47102775) (.lf 42233784 53454340)) (.spT (.lf 37274756 47069715) (.lf 42316352 53433698)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37346397 47035616) (.lf 42397683 53411831)) (.spT (.lf 37419410 47002429) (.lf 42480572 53391108))) (.spC (.spT (.lf 37409435 46886044) (.lf 42563623 53370346)) (.spT (.lf 37482571 46852563) (.lf 42646837 53349542)))) (.spC (.spC (.spT (.lf 37555548 46985922) (.lf 42729868 53328637)) (.spT (.lf 37628935 46952654) (.lf 42813366 53307763))) (.spC (.spT (.lf 37702645 46940174) (.lf 42897231 53307732)) (.spT (.lf 37776355 46906759) (.lf 42981097 53286766))))) (.spC (.spC (.spC (.spT (.lf 37868531 46891436) (.lf 43085973 53287010)) (.spT (.lf 37942565 46857874) (.lf 43170207 53265951))) (.spC (.spT (.lf 38016744 46845346) (.lf 43254607 53265951)) (.spT (.lf 38091068 46832793) (.lf 43339171 53265951)))) (.spC (.spC (.spT (.lf 38183938 46817026) (.lf 43444836 53265869)) (.spT (.lf 38258553 46783200) (.lf 43529731 53244645))) (.spC (.spT (.lf 38352186 46767387) (.lf 43636265 53244645)) (.spT (.lf 38427166 46754723) (.lf 43721576 53244645))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B13_sub_81_p0 c4_B13_sub_81_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B13_sub_81_p2 c4_B13_sub_81_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B13_sub_81_p4 c4_B13_sub_81_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B13_sub_81_p6 c4_B13_sub_81_p7)))

private theorem c4_B13_sub_82_p0 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60424005 78972200) (.lf 69993418 91549142)) (.spT (.lf 60689930 78882622) (.lf 70301457 91514915))) (.spC (.spT (.lf 60957304 78826970) (.lf 70611176 91514915)) (.spT (.lf 61285513 79035965) (.lf 70991364 91514915)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_82_p1 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61525410 78987795) (.lf 71269253 91515594)) (.spT (.lf 61576945 78920310) (.lf 71653172 91515594))) (.spC (.spT (.lf 61848065 78864511) (.lf 71968657 91515251)) (.spT (.lf 62211521 78860656) (.lf 72391588 91585740)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_82_p2 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 62516566 78867755) (.lf 72746550 91655234)) (.spT (.lf 62822720 78840758) (.lf 73102801 91690859))) (.spC (.spT (.lf 63191305 78800851) (.lf 73531700 91726345)) (.spT (.lf 63500460 78809563) (.lf 73891444 91798294)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_82_p3 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 63871729 78950320) (.lf 74323467 91869829)) (.spT (.lf 64330087 79142071) (.lf 74687085 91978914))) (.spC (.spT (.lf 64561404 79176147) (.lf 75125998 92088428)) (.spT (.lf 64940805 79173848) (.lf 75567483 92162009)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_82 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 60424005 78972200) (.lf 69993418 91549142)) (.spT (.lf 60689930 78882622) (.lf 70301457 91514915))) (.spC (.spT (.lf 60957304 78826970) (.lf 70611176 91514915)) (.spT (.lf 61285513 79035965) (.lf 70991364 91514915)))) (.spC (.spC (.spT (.lf 61525410 78987795) (.lf 71269253 91515594)) (.spT (.lf 61576945 78920310) (.lf 71653172 91515594))) (.spC (.spT (.lf 61848065 78864511) (.lf 71968657 91515251)) (.spT (.lf 62211521 78860656) (.lf 72391588 91585740))))) (.spC (.spC (.spC (.spT (.lf 62516566 78867755) (.lf 72746550 91655234)) (.spT (.lf 62822720 78840758) (.lf 73102801 91690859))) (.spC (.spT (.lf 63191305 78800851) (.lf 73531700 91726345)) (.spT (.lf 63500460 78809563) (.lf 73891444 91798294)))) (.spC (.spC (.spT (.lf 63871729 78950320) (.lf 74323467 91869829)) (.spT (.lf 64330087 79142071) (.lf 74687085 91978914))) (.spC (.spT (.lf 64561404 79176147) (.lf 75125998 92088428)) (.spT (.lf 64940805 79173848) (.lf 75567483 92162009)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B13_sub_82_p0 c4_B13_sub_82_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B13_sub_82_p2 c4_B13_sub_82_p3))

private theorem c4_B13_sub_83_p0 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 108488317 141787400) (.lf 127399125 166670042)) (.spT (.lf 109659438 141768842) (.lf 128774385 166920089))) (.spC (.spT (.lf 110952173 141851862) (.lf 130292459 167299608)) (.spT (.lf 112260057 142450809) (.lf 131828323 167683574)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_83_p1 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 113055050 142539754) (.lf 133373700 168068313)) (.spT (.lf 114498779 142737812) (.lf 135076901 168592375))) (.spC (.spT (.lf 115965378 143472892) (.lf 136807082 169124220)) (.spT (.lf 117446272 143817261) (.lf 138554128 169796160)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_83 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 108488317 141787400) (.lf 127399125 166670042)) (.spT (.lf 109659438 141768842) (.lf 128774385 166920089))) (.spC (.spT (.lf 110952173 141851862) (.lf 130292459 167299608)) (.spT (.lf 112260057 142450809) (.lf 131828323 167683574)))) (.spC (.spC (.spT (.lf 113055050 142539754) (.lf 133373700 168068313)) (.spT (.lf 114498779 142737812) (.lf 135076901 168592375))) (.spC (.spT (.lf 115965378 143472892) (.lf 136807082 169124220)) (.spT (.lf 117446272 143817261) (.lf 138554128 169796160))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B13_sub_83_p0 c4_B13_sub_83_p1)

theorem c4_B13_sub_84 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 204337967 266770316) (.lf 242178331 316908799)) (.spT (.lf 209309427 268318927) (.lf 248646002 318825146))) (.spC (.spT (.lf 215181279 269982806) (.lf 255029664 320789497)) (.spT (.lf 220720599 272221812) (.lf 261594784 323314543)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_85 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 397304803 517595816) (.lf 397304803 517595816)) (.lf 544454730 714408843)) (.spT (.spC (.lf 418671829 525352212) (.lf 418671829 525352212)) (.lf 575066642 725459862))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_86 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 689794597 909673710) (.lf 761152658 1006304419)) (.lf 780982287 1013931199)) (.lf 1066619327 1393575366)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_87 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1333117533 1760380426) (.lf 1586637747 2110751059)) (.spT (.lf 1937944887 2605798997) (.lf 2043926249 2757200942))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_bot_s2_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36438740 47715788) (.lf 41275741 54003889)) (.spT (.lf 36492169 47646047) (.lf 41336263 53943368))) (.spC (.spT (.lf 36545642 47576228) (.lf 41396833 53882777)) (.spT (.lf 36599202 47526539) (.lf 41457503 53842331)))) (.spC (.spC (.spT (.lf 36652701 47476850) (.lf 41518104 53801874)) (.spT (.lf 36706444 47426992) (.lf 41578981 53761289))) (.spC (.spT (.lf 36778259 47373915) (.lf 41660329 53720606)) (.spT (.lf 36832160 47405397) (.lf 41721385 53679902))))) (.spC (.spC (.spC (.spT (.lf 36904174 47352062) (.lf 41802959 53638835)) (.spT (.lf 36958286 47301981) (.lf 41864253 53597972))) (.spC (.spT (.lf 37030488 47269289) (.lf 41946039 53577580)) (.spT (.lf 37002712 47219061) (.lf 42007514 53536597)))) (.spC (.spC (.spT (.lf 37075055 47186218) (.lf 42089641 53516105)) (.spT (.lf 37129417 47135793) (.lf 42151356 53474962))) (.spC (.spT (.lf 37202025 47102775) (.lf 42233784 53454340)) (.spT (.lf 37274756 47069715) (.lf 42316352 53433698)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37346397 47035616) (.lf 42397683 53411831)) (.spT (.lf 37419410 47002429) (.lf 42480572 53391108))) (.spC (.spT (.lf 37409435 46886044) (.lf 42563623 53370346)) (.spT (.lf 37482571 46852563) (.lf 42646837 53349542)))) (.spC (.spC (.spT (.lf 37555548 46985922) (.lf 42729868 53328637)) (.spT (.lf 37628935 46952654) (.lf 42813366 53307763))) (.spC (.spT (.lf 37702645 46940174) (.lf 42897231 53307732)) (.spT (.lf 37776355 46906759) (.lf 42981097 53286766))))) (.spC (.spC (.spC (.spT (.lf 37868531 46891436) (.lf 43085973 53287010)) (.spT (.lf 37942565 46857874) (.lf 43170207 53265951))) (.spC (.spT (.lf 38016744 46845346) (.lf 43254607 53265951)) (.spT (.lf 38091068 46832793) (.lf 43339171 53265951)))) (.spC (.spC (.spT (.lf 38183938 46817026) (.lf 43444836 53265869)) (.spT (.lf 38258553 46783200) (.lf 43529731 53244645))) (.spC (.spT (.lf 38352186 46767387) (.lf 43636265 53244645)) (.spT (.lf 38427166 46754723) (.lf 43721576 53244645))))))) = true) ∧
    (evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 60424005 78972200) (.lf 69993418 91549142)) (.spT (.lf 60689930 78882622) (.lf 70301457 91514915))) (.spC (.spT (.lf 60957304 78826970) (.lf 70611176 91514915)) (.spT (.lf 61285513 79035965) (.lf 70991364 91514915)))) (.spC (.spC (.spT (.lf 61525410 78987795) (.lf 71269253 91515594)) (.spT (.lf 61576945 78920310) (.lf 71653172 91515594))) (.spC (.spT (.lf 61848065 78864511) (.lf 71968657 91515251)) (.spT (.lf 62211521 78860656) (.lf 72391588 91585740))))) (.spC (.spC (.spC (.spT (.lf 62516566 78867755) (.lf 72746550 91655234)) (.spT (.lf 62822720 78840758) (.lf 73102801 91690859))) (.spC (.spT (.lf 63191305 78800851) (.lf 73531700 91726345)) (.spT (.lf 63500460 78809563) (.lf 73891444 91798294)))) (.spC (.spC (.spT (.lf 63871729 78950320) (.lf 74323467 91869829)) (.spT (.lf 64330087 79142071) (.lf 74687085 91978914))) (.spC (.spT (.lf 64561404 79176147) (.lf 75125998 92088428)) (.spT (.lf 64940805 79173848) (.lf 75567483 92162009)))))) = true) ∧
    (evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 108488317 141787400) (.lf 127399125 166670042)) (.spT (.lf 109659438 141768842) (.lf 128774385 166920089))) (.spC (.spT (.lf 110952173 141851862) (.lf 130292459 167299608)) (.spT (.lf 112260057 142450809) (.lf 131828323 167683574)))) (.spC (.spC (.spT (.lf 113055050 142539754) (.lf 133373700 168068313)) (.spT (.lf 114498779 142737812) (.lf 135076901 168592375))) (.spC (.spT (.lf 115965378 143472892) (.lf 136807082 169124220)) (.spT (.lf 117446272 143817261) (.lf 138554128 169796160))))) = true) ∧
    (evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 204337967 266770316) (.lf 242178331 316908799)) (.spT (.lf 209309427 268318927) (.lf 248646002 318825146))) (.spC (.spT (.lf 215181279 269982806) (.lf 255029664 320789497)) (.spT (.lf 220720599 272221812) (.lf 261594784 323314543)))) = true) ∧
    (evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 397304803 517595816) (.lf 397304803 517595816)) (.lf 544454730 714408843)) (.spT (.spC (.lf 418671829 525352212) (.lf 418671829 525352212)) (.lf 575066642 725459862))) = true) ∧
    (evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 689794597 909673710) (.lf 761152658 1006304419)) (.lf 780982287 1013931199)) (.lf 1066619327 1393575366)) = true) ∧
    (evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1333117533 1760380426) (.lf 1586637747 2110751059)) (.spT (.lf 1937944887 2605798997) (.lf 2043926249 2757200942))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true) :=
  ⟨c4_B13_sub_81, c4_B13_sub_82, c4_B13_sub_83, c4_B13_sub_84, c4_B13_sub_85, c4_B13_sub_86, c4_B13_sub_87, c4_B13_bot_s2_0⟩
