-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P03_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:52:08.023302+00:00
-- url     : https://prove2.me/submissions/dd00cce6-8408-4b21-b094-782588c6c49f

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_74_p0 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41091155 41091155) (.lf 41388743 49361263)) (.spT (.lf 41046584 41046584) (.lf 41348345 49280465))) (.spC (.spT (.lf 41003051 41003051) (.lf 41328145 49219897)) (.spT (.lf 40960541 40960541) (.lf 41307975 49159387)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_74_p1 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40919034 40919034) (.lf 41287825 49119008)) (.spT (.lf 40878516 40878516) (.lf 41267675 49058557))) (.spC (.spT (.lf 40838970 40838970) (.lf 41247524 48998096)) (.spT (.lf 40800380 40800380) (.lf 41227384 48937675)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_74_p2 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40762730 40762730) (.lf 41207263 48877371)) (.spT (.lf 40726006 40726006) (.lf 41207263 48837130))) (.spC (.spT (.lf 40690192 40690192) (.lf 41187152 48776807)) (.spT (.lf 40655275 40655275) (.lf 41167041 48736585)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_74_p3 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40621240 40621240) (.lf 41146970 48676390)) (.spT (.lf 40588073 40588073) (.lf 41146970 48636207))) (.spC (.spT (.lf 40555762 40555762) (.lf 41126878 48575924)) (.spT (.lf 40524292 40524292) (.lf 41126878 48535761)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_74_p4 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40493652 40493652) (.lf 41106865 48495332)) (.spT (.lf 40463829 40463829) (.lf 41106865 48455188))) (.spC (.spT (.lf 40434809 40434809) (.lf 41086794 48394963)) (.spT (.lf 40406583 40406583) (.lf 41086794 48354840)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_74_p5 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40379137 40379137) (.lf 41066761 48314784)) (.spT (.lf 40352460 40352460) (.lf 41066761 48274680))) (.spC (.spT (.lf 40326542 40326542) (.lf 41066751 48234566)) (.spT (.lf 40301370 40301370) (.lf 41046709 48194481)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_74_p6 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40276936 40276936) (.lf 41046709 48154308)) (.spT (.lf 40253227 40253227) (.lf 41046709 48134266))) (.spC (.spT (.lf 40230234 40230234) (.lf 41046709 48094181)) (.spT (.lf 40207947 40207947) (.lf 41026667 48054097)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_74_p7 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40186356 40186356) (.lf 41026667 48014002)) (.spT (.lf 40165451 40165451) (.lf 41026667 47993970))) (.spC (.spT (.lf 40145224 40145224) (.lf 41026667 47953875)) (.spT (.lf 40125664 40125664) (.lf 41026667 47913810)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_74 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41091155 41091155) (.lf 41388743 49361263)) (.spT (.lf 41046584 41046584) (.lf 41348345 49280465))) (.spC (.spT (.lf 41003051 41003051) (.lf 41328145 49219897)) (.spT (.lf 40960541 40960541) (.lf 41307975 49159387)))) (.spC (.spC (.spT (.lf 40919034 40919034) (.lf 41287825 49119008)) (.spT (.lf 40878516 40878516) (.lf 41267675 49058557))) (.spC (.spT (.lf 40838970 40838970) (.lf 41247524 48998096)) (.spT (.lf 40800380 40800380) (.lf 41227384 48937675))))) (.spC (.spC (.spC (.spT (.lf 40762730 40762730) (.lf 41207263 48877371)) (.spT (.lf 40726006 40726006) (.lf 41207263 48837130))) (.spC (.spT (.lf 40690192 40690192) (.lf 41187152 48776807)) (.spT (.lf 40655275 40655275) (.lf 41167041 48736585)))) (.spC (.spC (.spT (.lf 40621240 40621240) (.lf 41146970 48676390)) (.spT (.lf 40588073 40588073) (.lf 41146970 48636207))) (.spC (.spT (.lf 40555762 40555762) (.lf 41126878 48575924)) (.spT (.lf 40524292 40524292) (.lf 41126878 48535761)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40493652 40493652) (.lf 41106865 48495332)) (.spT (.lf 40463829 40463829) (.lf 41106865 48455188))) (.spC (.spT (.lf 40434809 40434809) (.lf 41086794 48394963)) (.spT (.lf 40406583 40406583) (.lf 41086794 48354840)))) (.spC (.spC (.spT (.lf 40379137 40379137) (.lf 41066761 48314784)) (.spT (.lf 40352460 40352460) (.lf 41066761 48274680))) (.spC (.spT (.lf 40326542 40326542) (.lf 41066751 48234566)) (.spT (.lf 40301370 40301370) (.lf 41046709 48194481))))) (.spC (.spC (.spC (.spT (.lf 40276936 40276936) (.lf 41046709 48154308)) (.spT (.lf 40253227 40253227) (.lf 41046709 48134266))) (.spC (.spT (.lf 40230234 40230234) (.lf 41046709 48094181)) (.spT (.lf 40207947 40207947) (.lf 41026667 48054097)))) (.spC (.spC (.spT (.lf 40186356 40186356) (.lf 41026667 48014002)) (.spT (.lf 40165451 40165451) (.lf 41026667 47993970))) (.spC (.spT (.lf 40145224 40145224) (.lf 41026667 47953875)) (.spT (.lf 40125664 40125664) (.lf 41026667 47913810))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) c4_B4_sub_74_p0 c4_B4_sub_74_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B4_sub_74_p2 c4_B4_sub_74_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B4_sub_74_p4 c4_B4_sub_74_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B4_sub_74_p6 c4_B4_sub_74_p7)))

private theorem c4_B4_sub_75_p0 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 70760050 70760050) (.lf 71584022 87755757)) (.spT (.lf 61736854 75464257) (.lf 71514184 87476405))) (.spC (.spT (.lf 61616348 75208556) (.lf 71374593 87197257)) (.spT (.lf 61804533 75225836) (.lf 71270092 86918586)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_75_p1 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61744117 74993343) (.lf 71200424 86674662)) (.spT (.lf 61683850 74796252) (.lf 71130926 86466169))) (.spC (.spT (.lf 61593566 74570362) (.lf 71026815 86223198)) (.spT (.lf 61563491 74367965) (.lf 70992134 86015112)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_75_p2 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61504511 74174372) (.lf 70924120 85810361)) (.spT (.lf 61474479 74006899) (.lf 70889489 85637206))) (.spC (.spT (.lf 61444477 73839505) (.lf 70854892 85464136)) (.spT (.lf 61414475 73672196) (.lf 70820295 85291151)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_75_p3 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61384619 73505719) (.lf 70785867 85119025)) (.spT (.lf 61108111 73367465) (.lf 70785867 84980771))) (.spC (.spT (.lf 61078288 73234981) (.lf 70751320 84842619)) (.spT (.lf 61078288 73096794) (.lf 70751320 84704433)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_75_p4 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61078463 72960259) (.lf 70751523 84567931)) (.spT (.lf 61078463 72822072) (.lf 70751523 84429744))) (.spC (.spT (.lf 60802090 72442059) (.lf 70751523 84326104)) (.spT (.lf 60802090 72338420) (.lf 70751523 84222464)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_75_p5 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60831720 72229123) (.lf 70786002 84118959)) (.spT (.lf 60831720 72125483) (.lf 70786002 84015319))) (.spC (.spT (.lf 60861467 72050441) (.lf 70820616 83946091)) (.spT (.lf 60861467 71946700) (.lf 70820616 83842350)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_75_p6 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60891097 71871916) (.lf 70855095 83773358)) (.spT (.lf 60920844 71796874) (.lf 70889709 83704130))) (.spC (.spT (.lf 60980337 71993234) (.lf 70958937 83634935)) (.spT (.lf 61010112 71918254) (.lf 70993585 83565639)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_75_p7 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61039844 71843282) (.lf 71028183 83496343)) (.spT (.lf 61099483 71797198) (.lf 71097580 83461645))) (.spC (.spT (.lf 61129302 71756807) (.lf 71132279 83426946)) (.spT (.lf 61189028 71710655) (.lf 71201778 83392196)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_75 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 70760050 70760050) (.lf 71584022 87755757)) (.spT (.lf 61736854 75464257) (.lf 71514184 87476405))) (.spC (.spT (.lf 61616348 75208556) (.lf 71374593 87197257)) (.spT (.lf 61804533 75225836) (.lf 71270092 86918586)))) (.spC (.spC (.spT (.lf 61744117 74993343) (.lf 71200424 86674662)) (.spT (.lf 61683850 74796252) (.lf 71130926 86466169))) (.spC (.spT (.lf 61593566 74570362) (.lf 71026815 86223198)) (.spT (.lf 61563491 74367965) (.lf 70992134 86015112))))) (.spC (.spC (.spC (.spT (.lf 61504511 74174372) (.lf 70924120 85810361)) (.spT (.lf 61474479 74006899) (.lf 70889489 85637206))) (.spC (.spT (.lf 61444477 73839505) (.lf 70854892 85464136)) (.spT (.lf 61414475 73672196) (.lf 70820295 85291151)))) (.spC (.spC (.spT (.lf 61384619 73505719) (.lf 70785867 85119025)) (.spT (.lf 61108111 73367465) (.lf 70785867 84980771))) (.spC (.spT (.lf 61078288 73234981) (.lf 70751320 84842619)) (.spT (.lf 61078288 73096794) (.lf 70751320 84704433)))))) (.spC (.spC (.spC (.spC (.spT (.lf 61078463 72960259) (.lf 70751523 84567931)) (.spT (.lf 61078463 72822072) (.lf 70751523 84429744))) (.spC (.spT (.lf 60802090 72442059) (.lf 70751523 84326104)) (.spT (.lf 60802090 72338420) (.lf 70751523 84222464)))) (.spC (.spC (.spT (.lf 60831720 72229123) (.lf 70786002 84118959)) (.spT (.lf 60831720 72125483) (.lf 70786002 84015319))) (.spC (.spT (.lf 60861467 72050441) (.lf 70820616 83946091)) (.spT (.lf 60861467 71946700) (.lf 70820616 83842350))))) (.spC (.spC (.spC (.spT (.lf 60891097 71871916) (.lf 70855095 83773358)) (.spT (.lf 60920844 71796874) (.lf 70889709 83704130))) (.spC (.spT (.lf 60980337 71993234) (.lf 70958937 83634935)) (.spT (.lf 61010112 71918254) (.lf 70993585 83565639)))) (.spC (.spC (.spT (.lf 61039844 71843282) (.lf 71028183 83496343)) (.spT (.lf 61099483 71797198) (.lf 71097580 83461645))) (.spC (.spT (.lf 61129302 71756807) (.lf 71132279 83426946)) (.spT (.lf 61189028 71710655) (.lf 71201778 83392196))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B4_sub_75_p0 c4_B4_sub_75_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B4_sub_75_p2 c4_B4_sub_75_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B4_sub_75_p4 c4_B4_sub_75_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B4_sub_75_p6 c4_B4_sub_75_p7)))

private theorem c4_B4_sub_76_p0 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 109839357 135234786) (.lf 128985667 158915749)) (.spT (.lf 109732092 134502137) (.lf 128859705 158159973))) (.spC (.spT (.lf 109625037 133896142) (.lf 128733988 157530898)) (.spT (.lf 109678565 133381735) (.lf 128796846 157028031)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_76_p1 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 109678565 132877884) (.lf 128796846 156524180)) (.spT (.lf 109732092 132489194) (.lf 128859705 156147030))) (.spC (.spT (.lf 109785725 132037253) (.lf 128922686 155706653)) (.spT (.lf 109442280 131687658) (.lf 129111630 155391746)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_76_p2 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 109544783 131413639) (.lf 129232555 155139929)) (.spT (.lf 109705405 131126196) (.lf 129422045 154887275))) (.spC (.spT (.lf 109866028 130901731) (.lf 129611536 154697599)) (.spT (.lf 110080820 130728512) (.lf 129864931 154570901)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_76_p3 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 110350156 131050886) (.lf 130182672 154443084)) (.spT (.lf 110565789 130941579) (.lf 130437059 154379488))) (.spC (.spT (.lf 110836201 130884256) (.lf 130756071 154379488)) (.spT (.lf 111161393 130815321) (.lf 131139708 154379488)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_76 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 109839357 135234786) (.lf 128985667 158915749)) (.spT (.lf 109732092 134502137) (.lf 128859705 158159973))) (.spC (.spT (.lf 109625037 133896142) (.lf 128733988 157530898)) (.spT (.lf 109678565 133381735) (.lf 128796846 157028031)))) (.spC (.spC (.spT (.lf 109678565 132877884) (.lf 128796846 156524180)) (.spT (.lf 109732092 132489194) (.lf 128859705 156147030))) (.spC (.spT (.lf 109785725 132037253) (.lf 128922686 155706653)) (.spT (.lf 109442280 131687658) (.lf 129111630 155391746))))) (.spC (.spC (.spC (.spT (.lf 109544783 131413639) (.lf 129232555 155139929)) (.spT (.lf 109705405 131126196) (.lf 129422045 154887275))) (.spC (.spT (.lf 109866028 130901731) (.lf 129611536 154697599)) (.spT (.lf 110080820 130728512) (.lf 129864931 154570901)))) (.spC (.spC (.spT (.lf 110350156 131050886) (.lf 130182672 154443084)) (.spT (.lf 110565789 130941579) (.lf 130437059 154379488))) (.spC (.spT (.lf 110836201 130884256) (.lf 130756071 154379488)) (.spT (.lf 111161393 130815321) (.lf 131139708 154379488)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B4_sub_76_p0 c4_B4_sub_76_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B4_sub_76_p2 c4_B4_sub_76_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41091155 41091155) (.lf 41388743 49361263)) (.spT (.lf 41046584 41046584) (.lf 41348345 49280465))) (.spC (.spT (.lf 41003051 41003051) (.lf 41328145 49219897)) (.spT (.lf 40960541 40960541) (.lf 41307975 49159387)))) (.spC (.spC (.spT (.lf 40919034 40919034) (.lf 41287825 49119008)) (.spT (.lf 40878516 40878516) (.lf 41267675 49058557))) (.spC (.spT (.lf 40838970 40838970) (.lf 41247524 48998096)) (.spT (.lf 40800380 40800380) (.lf 41227384 48937675))))) (.spC (.spC (.spC (.spT (.lf 40762730 40762730) (.lf 41207263 48877371)) (.spT (.lf 40726006 40726006) (.lf 41207263 48837130))) (.spC (.spT (.lf 40690192 40690192) (.lf 41187152 48776807)) (.spT (.lf 40655275 40655275) (.lf 41167041 48736585)))) (.spC (.spC (.spT (.lf 40621240 40621240) (.lf 41146970 48676390)) (.spT (.lf 40588073 40588073) (.lf 41146970 48636207))) (.spC (.spT (.lf 40555762 40555762) (.lf 41126878 48575924)) (.spT (.lf 40524292 40524292) (.lf 41126878 48535761)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40493652 40493652) (.lf 41106865 48495332)) (.spT (.lf 40463829 40463829) (.lf 41106865 48455188))) (.spC (.spT (.lf 40434809 40434809) (.lf 41086794 48394963)) (.spT (.lf 40406583 40406583) (.lf 41086794 48354840)))) (.spC (.spC (.spT (.lf 40379137 40379137) (.lf 41066761 48314784)) (.spT (.lf 40352460 40352460) (.lf 41066761 48274680))) (.spC (.spT (.lf 40326542 40326542) (.lf 41066751 48234566)) (.spT (.lf 40301370 40301370) (.lf 41046709 48194481))))) (.spC (.spC (.spC (.spT (.lf 40276936 40276936) (.lf 41046709 48154308)) (.spT (.lf 40253227 40253227) (.lf 41046709 48134266))) (.spC (.spT (.lf 40230234 40230234) (.lf 41046709 48094181)) (.spT (.lf 40207947 40207947) (.lf 41026667 48054097)))) (.spC (.spC (.spT (.lf 40186356 40186356) (.lf 41026667 48014002)) (.spT (.lf 40165451 40165451) (.lf 41026667 47993970))) (.spC (.spT (.lf 40145224 40145224) (.lf 41026667 47953875)) (.spT (.lf 40125664 40125664) (.lf 41026667 47913810))))))) = true) ∧
    (evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 70760050 70760050) (.lf 71584022 87755757)) (.spT (.lf 61736854 75464257) (.lf 71514184 87476405))) (.spC (.spT (.lf 61616348 75208556) (.lf 71374593 87197257)) (.spT (.lf 61804533 75225836) (.lf 71270092 86918586)))) (.spC (.spC (.spT (.lf 61744117 74993343) (.lf 71200424 86674662)) (.spT (.lf 61683850 74796252) (.lf 71130926 86466169))) (.spC (.spT (.lf 61593566 74570362) (.lf 71026815 86223198)) (.spT (.lf 61563491 74367965) (.lf 70992134 86015112))))) (.spC (.spC (.spC (.spT (.lf 61504511 74174372) (.lf 70924120 85810361)) (.spT (.lf 61474479 74006899) (.lf 70889489 85637206))) (.spC (.spT (.lf 61444477 73839505) (.lf 70854892 85464136)) (.spT (.lf 61414475 73672196) (.lf 70820295 85291151)))) (.spC (.spC (.spT (.lf 61384619 73505719) (.lf 70785867 85119025)) (.spT (.lf 61108111 73367465) (.lf 70785867 84980771))) (.spC (.spT (.lf 61078288 73234981) (.lf 70751320 84842619)) (.spT (.lf 61078288 73096794) (.lf 70751320 84704433)))))) (.spC (.spC (.spC (.spC (.spT (.lf 61078463 72960259) (.lf 70751523 84567931)) (.spT (.lf 61078463 72822072) (.lf 70751523 84429744))) (.spC (.spT (.lf 60802090 72442059) (.lf 70751523 84326104)) (.spT (.lf 60802090 72338420) (.lf 70751523 84222464)))) (.spC (.spC (.spT (.lf 60831720 72229123) (.lf 70786002 84118959)) (.spT (.lf 60831720 72125483) (.lf 70786002 84015319))) (.spC (.spT (.lf 60861467 72050441) (.lf 70820616 83946091)) (.spT (.lf 60861467 71946700) (.lf 70820616 83842350))))) (.spC (.spC (.spC (.spT (.lf 60891097 71871916) (.lf 70855095 83773358)) (.spT (.lf 60920844 71796874) (.lf 70889709 83704130))) (.spC (.spT (.lf 60980337 71993234) (.lf 70958937 83634935)) (.spT (.lf 61010112 71918254) (.lf 70993585 83565639)))) (.spC (.spC (.spT (.lf 61039844 71843282) (.lf 71028183 83496343)) (.spT (.lf 61099483 71797198) (.lf 71097580 83461645))) (.spC (.spT (.lf 61129302 71756807) (.lf 71132279 83426946)) (.spT (.lf 61189028 71710655) (.lf 71201778 83392196))))))) = true) ∧
    (evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 109839357 135234786) (.lf 128985667 158915749)) (.spT (.lf 109732092 134502137) (.lf 128859705 158159973))) (.spC (.spT (.lf 109625037 133896142) (.lf 128733988 157530898)) (.spT (.lf 109678565 133381735) (.lf 128796846 157028031)))) (.spC (.spC (.spT (.lf 109678565 132877884) (.lf 128796846 156524180)) (.spT (.lf 109732092 132489194) (.lf 128859705 156147030))) (.spC (.spT (.lf 109785725 132037253) (.lf 128922686 155706653)) (.spT (.lf 109442280 131687658) (.lf 129111630 155391746))))) (.spC (.spC (.spC (.spT (.lf 109544783 131413639) (.lf 129232555 155139929)) (.spT (.lf 109705405 131126196) (.lf 129422045 154887275))) (.spC (.spT (.lf 109866028 130901731) (.lf 129611536 154697599)) (.spT (.lf 110080820 130728512) (.lf 129864931 154570901)))) (.spC (.spC (.spT (.lf 110350156 131050886) (.lf 130182672 154443084)) (.spT (.lf 110565789 130941579) (.lf 130437059 154379488))) (.spC (.spT (.lf 110836201 130884256) (.lf 130756071 154379488)) (.spT (.lf 111161393 130815321) (.lf 131139708 154379488)))))) = true) :=
  ⟨c4_B4_sub_74, c4_B4_sub_75, c4_B4_sub_76⟩
