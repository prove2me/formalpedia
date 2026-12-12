-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P09_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:19:32.041455+00:00
-- url     : https://prove2.me/submissions/46067196-1eda-49a4-b17d-2d9059291757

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

private theorem c4_B0d_sub_158_p0 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41081569 41081569) (.lf 51870806 51870806)) (.spT (.lf 41082073 41082073) (.lf 51894551 51894551))) (.spC (.spT (.lf 41084099 41084099) (.lf 45880763 47022232)) (.spT (.lf 41087624 41087624) (.lf 45903165 47022232)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_158_p1 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41092623 41092623) (.lf 45925590 47044668)) (.spT (.lf 41099075 41099075) (.lf 52006641 52006641))) (.spC (.spT (.lf 41106958 41106958) (.lf 52038818 52038818)) (.spT (.lf 41116250 41116250) (.lf 52072612 52072612)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_158_p2 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41126931 41126931) (.lf 52107999 52107999)) (.spT (.lf 41138981 41138981) (.lf 52144961 52144961))) (.spC (.spT (.lf 41152382 41152382) (.lf 52183476 52183476)) (.spT (.lf 41167114 41167114) (.lf 52223524 52223524)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_158_p3 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41183160 41183160) (.lf 52265088 52265088)) (.spT (.lf 41200503 41200503) (.lf 52308150 52308150))) (.spC (.spT (.lf 41219126 41219126) (.lf 52352691 52352691)) (.spT (.lf 41239013 41239013) (.lf 52398695 52398695)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_158_p4 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41260149 41260149) (.lf 52446147 52446147)) (.spT (.lf 41282518 41282518) (.lf 52495029 52495029))) (.spC (.spT (.lf 41306106 41306106) (.lf 52545328 52545328)) (.spT (.lf 41330900 41330900) (.lf 52597028 52597028)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_158_p5 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41356885 41356885) (.lf 52650117 52650117)) (.spT (.lf 41384048 41384048) (.lf 52704579 52704579))) (.spC (.spT (.lf 41412377 41412377) (.lf 52760404 52760404)) (.spT (.lf 41441860 41441860) (.lf 52817577 52817577)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_158_p6 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41472486 41472486) (.lf 52876087 52876087)) (.spT (.lf 41504241 41504241) (.lf 52935923 52935923))) (.spC (.spT (.lf 41537117 41537117) (.lf 52997074 52997074)) (.spT (.lf 41571102 41571102) (.lf 53059528 53059528)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_158_p7 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41606186 41606186) (.lf 53123276 53123276)) (.spT (.lf 41642360 41642360) (.lf 53188308 53188308))) (.spC (.spT (.lf 41679613 41679613) (.lf 53254615 53254615)) (.spT (.lf 41717937 41717937) (.lf 53322187 53322187)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_158 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41081569 41081569) (.lf 51870806 51870806)) (.spT (.lf 41082073 41082073) (.lf 51894551 51894551))) (.spC (.spT (.lf 41084099 41084099) (.lf 45880763 47022232)) (.spT (.lf 41087624 41087624) (.lf 45903165 47022232)))) (.spC (.spC (.spT (.lf 41092623 41092623) (.lf 45925590 47044668)) (.spT (.lf 41099075 41099075) (.lf 52006641 52006641))) (.spC (.spT (.lf 41106958 41106958) (.lf 52038818 52038818)) (.spT (.lf 41116250 41116250) (.lf 52072612 52072612))))) (.spC (.spC (.spC (.spT (.lf 41126931 41126931) (.lf 52107999 52107999)) (.spT (.lf 41138981 41138981) (.lf 52144961 52144961))) (.spC (.spT (.lf 41152382 41152382) (.lf 52183476 52183476)) (.spT (.lf 41167114 41167114) (.lf 52223524 52223524)))) (.spC (.spC (.spT (.lf 41183160 41183160) (.lf 52265088 52265088)) (.spT (.lf 41200503 41200503) (.lf 52308150 52308150))) (.spC (.spT (.lf 41219126 41219126) (.lf 52352691 52352691)) (.spT (.lf 41239013 41239013) (.lf 52398695 52398695)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41260149 41260149) (.lf 52446147 52446147)) (.spT (.lf 41282518 41282518) (.lf 52495029 52495029))) (.spC (.spT (.lf 41306106 41306106) (.lf 52545328 52545328)) (.spT (.lf 41330900 41330900) (.lf 52597028 52597028)))) (.spC (.spC (.spT (.lf 41356885 41356885) (.lf 52650117 52650117)) (.spT (.lf 41384048 41384048) (.lf 52704579 52704579))) (.spC (.spT (.lf 41412377 41412377) (.lf 52760404 52760404)) (.spT (.lf 41441860 41441860) (.lf 52817577 52817577))))) (.spC (.spC (.spC (.spT (.lf 41472486 41472486) (.lf 52876087 52876087)) (.spT (.lf 41504241 41504241) (.lf 52935923 52935923))) (.spC (.spT (.lf 41537117 41537117) (.lf 52997074 52997074)) (.spT (.lf 41571102 41571102) (.lf 53059528 53059528)))) (.spC (.spC (.spT (.lf 41606186 41606186) (.lf 53123276 53123276)) (.spT (.lf 41642360 41642360) (.lf 53188308 53188308))) (.spC (.spT (.lf 41679613 41679613) (.lf 53254615 53254615)) (.spT (.lf 41717937 41717937) (.lf 53322187 53322187))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B0d_sub_158_p0 c4_B0d_sub_158_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B0d_sub_158_p2 c4_B0d_sub_158_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B0d_sub_158_p4 c4_B0d_sub_158_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B0d_sub_158_p6 c4_B0d_sub_158_p7)))

private theorem c4_B0d_sub_159_p0 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 62660043 62660043) (.lf 67058626 68869750)) (.spT (.lf 62707029 62707029) (.lf 67124145 68902509))) (.lf 89685368 89685368)) (.spT (.spC (.lf 67189792 68967499) (.lf 67222615 69033146)) (.lf 89900508 89900508))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_159_p1 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62859580 62859580) (.lf 67353749 69092668)) (.spT (.lf 62914206 62914206) (.lf 67419556 69125571))) (.lf 90125400 90125400)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_159_p2 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62970678 62970678) (.lf 67485460 69185198)) (.spT (.lf 63028973 63028973) (.lf 67551461 69251198))) (.lf 90359812 90359812)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_159_p3 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63089068 63089068) (.lf 67650032 69343946)) (.spT (.lf 63150940 63150940) (.lf 67716193 69377026))) (.lf 90603529 90603529)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_159_p4 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63214569 63214569) (.lf 67794321 69448959)) (.spT (.lf 63279935 63279935) (.lf 67860526 69515165))) (.lf 90856353 90856353)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_159_p5 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63347017 63347017) (.lf 67981049 69614093)) (.spT (.lf 63415796 63415796) (.lf 68047567 69680611))) (.lf 91118102 91118102)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_159_p6 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63486256 63486256) (.lf 68159423 69773879)) (.spT (.lf 63558377 63558377) (.lf 68259315 69840473))) (.lf 91388606 91388606)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_159_p7 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63632144 63632144) (.lf 68323742 69898465)) (.spT (.lf 63707540 63707540) (.lf 68423923 69998646))) (.lf 91667713 91667713)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_159_p8 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63784549 63784549) (.lf 68535882 70092599)) (.spT (.lf 63863157 63863157) (.lf 68636178 70159463))) (.lf 91955280 91955280)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_159_p9 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63943348 63943348) (.lf 68737196 70253932)) (.spT (.lf 64025111 64025111) (.lf 68837787 70354523))) (.lf 92251177 92251177)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_159_p10 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64108430 64108430) (.lf 68927122 70420994)) (.spT (.lf 64193293 64193293) (.lf 69028238 70522110))) (.lf 92555286 92555286)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_159_p11 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64279689 64279689) (.lf 69141607 70628880)) (.spT (.lf 64367605 64367605) (.lf 69242889 70696402))) (.lf 92867501 92867501)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_159_p12 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64457030 64457030) (.lf 69378394 70825344)) (.spT (.lf 64547954 64547954) (.lf 69480022 70893097))) (.lf 93187722 93187722)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_159_p13 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64640366 64640366) (.lf 69581652 70988162)) (.spT (.lf 64734256 64734256) (.lf 69683628 71124130))) (.lf 93515864 93515864)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_159_p14 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64829616 64829616) (.lf 69819862 71219760)) (.spT (.lf 64926436 64926436) (.lf 69956362 71322135))) (.lf 93851847 93851847)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_159 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 62660043 62660043) (.lf 67058626 68869750)) (.spT (.lf 62707029 62707029) (.lf 67124145 68902509))) (.lf 89685368 89685368)) (.spT (.spC (.lf 67189792 68967499) (.lf 67222615 69033146)) (.lf 89900508 89900508))) (.spC (.spT (.spC (.spT (.lf 62859580 62859580) (.lf 67353749 69092668)) (.spT (.lf 62914206 62914206) (.lf 67419556 69125571))) (.lf 90125400 90125400)) (.spT (.spC (.spT (.lf 62970678 62970678) (.lf 67485460 69185198)) (.spT (.lf 63028973 63028973) (.lf 67551461 69251198))) (.lf 90359812 90359812)))) (.spC (.spC (.spT (.spC (.spT (.lf 63089068 63089068) (.lf 67650032 69343946)) (.spT (.lf 63150940 63150940) (.lf 67716193 69377026))) (.lf 90603529 90603529)) (.spT (.spC (.spT (.lf 63214569 63214569) (.lf 67794321 69448959)) (.spT (.lf 63279935 63279935) (.lf 67860526 69515165))) (.lf 90856353 90856353))) (.spC (.spT (.spC (.spT (.lf 63347017 63347017) (.lf 67981049 69614093)) (.spT (.lf 63415796 63415796) (.lf 68047567 69680611))) (.lf 91118102 91118102)) (.spT (.spC (.spT (.lf 63486256 63486256) (.lf 68159423 69773879)) (.spT (.lf 63558377 63558377) (.lf 68259315 69840473))) (.lf 91388606 91388606))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 63632144 63632144) (.lf 68323742 69898465)) (.spT (.lf 63707540 63707540) (.lf 68423923 69998646))) (.lf 91667713 91667713)) (.spT (.spC (.spT (.lf 63784549 63784549) (.lf 68535882 70092599)) (.spT (.lf 63863157 63863157) (.lf 68636178 70159463))) (.lf 91955280 91955280))) (.spC (.spT (.spC (.spT (.lf 63943348 63943348) (.lf 68737196 70253932)) (.spT (.lf 64025111 64025111) (.lf 68837787 70354523))) (.lf 92251177 92251177)) (.spT (.spC (.spT (.lf 64108430 64108430) (.lf 68927122 70420994)) (.spT (.lf 64193293 64193293) (.lf 69028238 70522110))) (.lf 92555286 92555286)))) (.spC (.spC (.spT (.spC (.spT (.lf 64279689 64279689) (.lf 69141607 70628880)) (.spT (.lf 64367605 64367605) (.lf 69242889 70696402))) (.lf 92867501 92867501)) (.spT (.spC (.spT (.lf 64457030 64457030) (.lf 69378394 70825344)) (.spT (.lf 64547954 64547954) (.lf 69480022 70893097))) (.lf 93187722 93187722))) (.spC (.spT (.spC (.spT (.lf 64640366 64640366) (.lf 69581652 70988162)) (.spT (.lf 64734256 64734256) (.lf 69683628 71124130))) (.lf 93515864 93515864)) (.spT (.spC (.spT (.lf 64829616 64829616) (.lf 69819862 71219760)) (.spT (.lf 64926436 64926436) (.lf 69956362 71322135))) (.lf 93851847 93851847)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B0d_sub_159_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) c4_B0d_sub_159_p1 c4_B0d_sub_159_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) c4_B0d_sub_159_p3 c4_B0d_sub_159_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) c4_B0d_sub_159_p5 c4_B0d_sub_159_p6))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) c4_B0d_sub_159_p7 c4_B0d_sub_159_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) c4_B0d_sub_159_p9 c4_B0d_sub_159_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) c4_B0d_sub_159_p11 c4_B0d_sub_159_p12) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) c4_B0d_sub_159_p13 c4_B0d_sub_159_p14))))

private theorem c4_B0d_sub_160_p0 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111287029 111287029) (.lf 120041414 123737973)) (.spT (.lf 111595989 111595989) (.lf 120451913 124031186))) (.lf 165560958 165560958)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_160_p1 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111916392 111916392) (.lf 120805376 124367986)) (.spT (.lf 112247983 112247983) (.lf 121277734 124781299))) (.lf 166679238 166679238)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_160_p2 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 112590526 112590526) (.lf 121591280 125098865)) (.spT (.lf 112943807 112943807) (.lf 122066246 125514460))) (.lf 167858393 167858393)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_160_p3 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113307626 113307626) (.lf 122484458 125856565)) (.spT (.lf 113681803 113681803) (.lf 122962913 126215406))) (.lf 169096335 169096335)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_160_p4 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 114066172 114066172) (.lf 123365181 126667031)) (.spT (.lf 114460580 114460580) (.lf 123848492 127029514))) (.lf 170391337 170391337)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_160_p5 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 114864891 114864891) (.lf 124350372 127546757)) (.spT (.lf 115278980 115278980) (.lf 124836591 127911421))) (.lf 171741992 171741992)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_160_p6 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 115702735 115702735) (.lf 125368089 128443957)) (.spT (.lf 116136056 116136056) (.lf 125859247 128935115))) (.lf 173147180 173147180)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_160_p7 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 116578854 116578854) (.lf 126431794 129399993)) (.spT (.lf 117031049 117031049) (.lf 126926151 129894350))) (.lf 174606034 174606034)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_160 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 111287029 111287029) (.lf 120041414 123737973)) (.spT (.lf 111595989 111595989) (.lf 120451913 124031186))) (.lf 165560958 165560958)) (.spT (.spC (.spT (.lf 111916392 111916392) (.lf 120805376 124367986)) (.spT (.lf 112247983 112247983) (.lf 121277734 124781299))) (.lf 166679238 166679238))) (.spC (.spT (.spC (.spT (.lf 112590526 112590526) (.lf 121591280 125098865)) (.spT (.lf 112943807 112943807) (.lf 122066246 125514460))) (.lf 167858393 167858393)) (.spT (.spC (.spT (.lf 113307626 113307626) (.lf 122484458 125856565)) (.spT (.lf 113681803 113681803) (.lf 122962913 126215406))) (.lf 169096335 169096335)))) (.spC (.spC (.spT (.spC (.spT (.lf 114066172 114066172) (.lf 123365181 126667031)) (.spT (.lf 114460580 114460580) (.lf 123848492 127029514))) (.lf 170391337 170391337)) (.spT (.spC (.spT (.lf 114864891 114864891) (.lf 124350372 127546757)) (.spT (.lf 115278980 115278980) (.lf 124836591 127911421))) (.lf 171741992 171741992))) (.spC (.spT (.spC (.spT (.lf 115702735 115702735) (.lf 125368089 128443957)) (.spT (.lf 116136056 116136056) (.lf 125859247 128935115))) (.lf 173147180 173147180)) (.spT (.spC (.spT (.lf 116578854 116578854) (.lf 126431794 129399993)) (.spT (.lf 117031049 117031049) (.lf 126926151 129894350))) (.lf 174606034 174606034))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B0d_sub_160_p0 c4_B0d_sub_160_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B0d_sub_160_p2 c4_B0d_sub_160_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B0d_sub_160_p4 c4_B0d_sub_160_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B0d_sub_160_p6 c4_B0d_sub_160_p7)))

private theorem c4_B0d_sub_161_p0 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 208857675 208857675) (.lf 225409322 234284238)) (.spT (.lf 210357986 210357986) (.lf 227289576 235722080))) (.spC (.lf 310409929 324528256) (.lf 310409929 324528256))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_161_p1 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 211932439 211932439) (.lf 229180934 237492287)) (.spT (.lf 213578658 213578658) (.lf 231092650 239179095))) (.lf 315603796 328180065)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_161_p2 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 215294703 215294703) (.lf 233016964 240981465)) (.spT (.lf 217079010 217079010) (.lf 235191483 242812639))) (.lf 321201583 333277750)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_161_p3 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 218930359 218930359) (.lf 237370739 244707634)) (.spT (.lf 220847837 220847837) (.lf 239473433 246810328))) (.lf 334908214 334908214)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_161 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 208857675 208857675) (.lf 225409322 234284238)) (.spT (.lf 210357986 210357986) (.lf 227289576 235722080))) (.spC (.lf 310409929 324528256) (.lf 310409929 324528256))) (.spT (.spC (.spT (.lf 211932439 211932439) (.lf 229180934 237492287)) (.spT (.lf 213578658 213578658) (.lf 231092650 239179095))) (.lf 315603796 328180065))) (.spC (.spT (.spC (.spT (.lf 215294703 215294703) (.lf 233016964 240981465)) (.spT (.lf 217079010 217079010) (.lf 235191483 242812639))) (.lf 321201583 333277750)) (.spT (.spC (.spT (.lf 218930359 218930359) (.lf 237370739 244707634)) (.spT (.lf 220847837 220847837) (.lf 239473433 246810328))) (.lf 334908214 334908214)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B0d_sub_161_p0 c4_B0d_sub_161_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B0d_sub_161_p2 c4_B0d_sub_161_p3))

private theorem c4_B0d_sub_162_p0 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 393304631 412848965) (.lf 433991317 457773847)) (.spT (.lf 400688809 419730590) (.lf 442139376 464635370))) (.spC (.spT (.lf 557429735 592541918) (.lf 597079549 636856416)) (.lf 601780963 640970153))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_162_p1 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 408689755 426327277) (.lf 450968005 472128715)) (.spT (.lf 415836693 432971398) (.lf 459845328 479674440))) (.spC (.lf 619645399 656048266) (.lf 625756300 662159167))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_162 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 393304631 412848965) (.lf 433991317 457773847)) (.spT (.lf 400688809 419730590) (.lf 442139376 464635370))) (.spC (.spT (.lf 557429735 592541918) (.lf 597079549 636856416)) (.lf 601780963 640970153))) (.spT (.spC (.spT (.lf 408689755 426327277) (.lf 450968005 472128715)) (.spT (.lf 415836693 432971398) (.lf 459845328 479674440))) (.spC (.lf 619645399 656048266) (.lf 625756300 662159167)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B0d_sub_162_p0 c4_B0d_sub_162_p1)

theorem c4_B0d_sub_163 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 763164686 822388494) (.lf 917771325 1001666405)) (.spT (.lf 795026432 847072845) (.lf 956087821 1030408682))) (.spC (.spT (.lf 1072332276 1182435897) (.lf 1146209030 1269744788)) (.lf 1166717740 1285696008))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_164_p0 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.lf 1433076104 1622763894) (.lf 1461623437 1639892294)) (.spC (.lf 1736458613 1989682518) (.lf 1736458613 1989682518))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_164_p1 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1984321329 2322920169) (.lf 1984321329 2322920169)) (.spC (.lf 2214864886 2639917560) (.spT (.lf 2261002230 2665083384) (.lf 2315528182 2740580856)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_164 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1433076104 1622763894) (.lf 1461623437 1639892294)) (.spC (.lf 1736458613 1989682518) (.lf 1736458613 1989682518))) (.spT (.spC (.lf 1984321329 2322920169) (.lf 1984321329 2322920169)) (.spC (.lf 2214864886 2639917560) (.spT (.lf 2261002230 2665083384) (.lf 2315528182 2740580856))))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0d_sub_164_p0 c4_B0d_sub_164_p1)

theorem c4_B0d_bot_s2_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41081569 41081569) (.lf 51870806 51870806)) (.spT (.lf 41082073 41082073) (.lf 51894551 51894551))) (.spC (.spT (.lf 41084099 41084099) (.lf 45880763 47022232)) (.spT (.lf 41087624 41087624) (.lf 45903165 47022232)))) (.spC (.spC (.spT (.lf 41092623 41092623) (.lf 45925590 47044668)) (.spT (.lf 41099075 41099075) (.lf 52006641 52006641))) (.spC (.spT (.lf 41106958 41106958) (.lf 52038818 52038818)) (.spT (.lf 41116250 41116250) (.lf 52072612 52072612))))) (.spC (.spC (.spC (.spT (.lf 41126931 41126931) (.lf 52107999 52107999)) (.spT (.lf 41138981 41138981) (.lf 52144961 52144961))) (.spC (.spT (.lf 41152382 41152382) (.lf 52183476 52183476)) (.spT (.lf 41167114 41167114) (.lf 52223524 52223524)))) (.spC (.spC (.spT (.lf 41183160 41183160) (.lf 52265088 52265088)) (.spT (.lf 41200503 41200503) (.lf 52308150 52308150))) (.spC (.spT (.lf 41219126 41219126) (.lf 52352691 52352691)) (.spT (.lf 41239013 41239013) (.lf 52398695 52398695)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41260149 41260149) (.lf 52446147 52446147)) (.spT (.lf 41282518 41282518) (.lf 52495029 52495029))) (.spC (.spT (.lf 41306106 41306106) (.lf 52545328 52545328)) (.spT (.lf 41330900 41330900) (.lf 52597028 52597028)))) (.spC (.spC (.spT (.lf 41356885 41356885) (.lf 52650117 52650117)) (.spT (.lf 41384048 41384048) (.lf 52704579 52704579))) (.spC (.spT (.lf 41412377 41412377) (.lf 52760404 52760404)) (.spT (.lf 41441860 41441860) (.lf 52817577 52817577))))) (.spC (.spC (.spC (.spT (.lf 41472486 41472486) (.lf 52876087 52876087)) (.spT (.lf 41504241 41504241) (.lf 52935923 52935923))) (.spC (.spT (.lf 41537117 41537117) (.lf 52997074 52997074)) (.spT (.lf 41571102 41571102) (.lf 53059528 53059528)))) (.spC (.spC (.spT (.lf 41606186 41606186) (.lf 53123276 53123276)) (.spT (.lf 41642360 41642360) (.lf 53188308 53188308))) (.spC (.spT (.lf 41679613 41679613) (.lf 53254615 53254615)) (.spT (.lf 41717937 41717937) (.lf 53322187 53322187))))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 62660043 62660043) (.lf 67058626 68869750)) (.spT (.lf 62707029 62707029) (.lf 67124145 68902509))) (.lf 89685368 89685368)) (.spT (.spC (.lf 67189792 68967499) (.lf 67222615 69033146)) (.lf 89900508 89900508))) (.spC (.spT (.spC (.spT (.lf 62859580 62859580) (.lf 67353749 69092668)) (.spT (.lf 62914206 62914206) (.lf 67419556 69125571))) (.lf 90125400 90125400)) (.spT (.spC (.spT (.lf 62970678 62970678) (.lf 67485460 69185198)) (.spT (.lf 63028973 63028973) (.lf 67551461 69251198))) (.lf 90359812 90359812)))) (.spC (.spC (.spT (.spC (.spT (.lf 63089068 63089068) (.lf 67650032 69343946)) (.spT (.lf 63150940 63150940) (.lf 67716193 69377026))) (.lf 90603529 90603529)) (.spT (.spC (.spT (.lf 63214569 63214569) (.lf 67794321 69448959)) (.spT (.lf 63279935 63279935) (.lf 67860526 69515165))) (.lf 90856353 90856353))) (.spC (.spT (.spC (.spT (.lf 63347017 63347017) (.lf 67981049 69614093)) (.spT (.lf 63415796 63415796) (.lf 68047567 69680611))) (.lf 91118102 91118102)) (.spT (.spC (.spT (.lf 63486256 63486256) (.lf 68159423 69773879)) (.spT (.lf 63558377 63558377) (.lf 68259315 69840473))) (.lf 91388606 91388606))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 63632144 63632144) (.lf 68323742 69898465)) (.spT (.lf 63707540 63707540) (.lf 68423923 69998646))) (.lf 91667713 91667713)) (.spT (.spC (.spT (.lf 63784549 63784549) (.lf 68535882 70092599)) (.spT (.lf 63863157 63863157) (.lf 68636178 70159463))) (.lf 91955280 91955280))) (.spC (.spT (.spC (.spT (.lf 63943348 63943348) (.lf 68737196 70253932)) (.spT (.lf 64025111 64025111) (.lf 68837787 70354523))) (.lf 92251177 92251177)) (.spT (.spC (.spT (.lf 64108430 64108430) (.lf 68927122 70420994)) (.spT (.lf 64193293 64193293) (.lf 69028238 70522110))) (.lf 92555286 92555286)))) (.spC (.spC (.spT (.spC (.spT (.lf 64279689 64279689) (.lf 69141607 70628880)) (.spT (.lf 64367605 64367605) (.lf 69242889 70696402))) (.lf 92867501 92867501)) (.spT (.spC (.spT (.lf 64457030 64457030) (.lf 69378394 70825344)) (.spT (.lf 64547954 64547954) (.lf 69480022 70893097))) (.lf 93187722 93187722))) (.spC (.spT (.spC (.spT (.lf 64640366 64640366) (.lf 69581652 70988162)) (.spT (.lf 64734256 64734256) (.lf 69683628 71124130))) (.lf 93515864 93515864)) (.spT (.spC (.spT (.lf 64829616 64829616) (.lf 69819862 71219760)) (.spT (.lf 64926436 64926436) (.lf 69956362 71322135))) (.lf 93851847 93851847)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 111287029 111287029) (.lf 120041414 123737973)) (.spT (.lf 111595989 111595989) (.lf 120451913 124031186))) (.lf 165560958 165560958)) (.spT (.spC (.spT (.lf 111916392 111916392) (.lf 120805376 124367986)) (.spT (.lf 112247983 112247983) (.lf 121277734 124781299))) (.lf 166679238 166679238))) (.spC (.spT (.spC (.spT (.lf 112590526 112590526) (.lf 121591280 125098865)) (.spT (.lf 112943807 112943807) (.lf 122066246 125514460))) (.lf 167858393 167858393)) (.spT (.spC (.spT (.lf 113307626 113307626) (.lf 122484458 125856565)) (.spT (.lf 113681803 113681803) (.lf 122962913 126215406))) (.lf 169096335 169096335)))) (.spC (.spC (.spT (.spC (.spT (.lf 114066172 114066172) (.lf 123365181 126667031)) (.spT (.lf 114460580 114460580) (.lf 123848492 127029514))) (.lf 170391337 170391337)) (.spT (.spC (.spT (.lf 114864891 114864891) (.lf 124350372 127546757)) (.spT (.lf 115278980 115278980) (.lf 124836591 127911421))) (.lf 171741992 171741992))) (.spC (.spT (.spC (.spT (.lf 115702735 115702735) (.lf 125368089 128443957)) (.spT (.lf 116136056 116136056) (.lf 125859247 128935115))) (.lf 173147180 173147180)) (.spT (.spC (.spT (.lf 116578854 116578854) (.lf 126431794 129399993)) (.spT (.lf 117031049 117031049) (.lf 126926151 129894350))) (.lf 174606034 174606034))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 208857675 208857675) (.lf 225409322 234284238)) (.spT (.lf 210357986 210357986) (.lf 227289576 235722080))) (.spC (.lf 310409929 324528256) (.lf 310409929 324528256))) (.spT (.spC (.spT (.lf 211932439 211932439) (.lf 229180934 237492287)) (.spT (.lf 213578658 213578658) (.lf 231092650 239179095))) (.lf 315603796 328180065))) (.spC (.spT (.spC (.spT (.lf 215294703 215294703) (.lf 233016964 240981465)) (.spT (.lf 217079010 217079010) (.lf 235191483 242812639))) (.lf 321201583 333277750)) (.spT (.spC (.spT (.lf 218930359 218930359) (.lf 237370739 244707634)) (.spT (.lf 220847837 220847837) (.lf 239473433 246810328))) (.lf 334908214 334908214)))) = true) ∧
    (evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 393304631 412848965) (.lf 433991317 457773847)) (.spT (.lf 400688809 419730590) (.lf 442139376 464635370))) (.spC (.spT (.lf 557429735 592541918) (.lf 597079549 636856416)) (.lf 601780963 640970153))) (.spT (.spC (.spT (.lf 408689755 426327277) (.lf 450968005 472128715)) (.spT (.lf 415836693 432971398) (.lf 459845328 479674440))) (.spC (.lf 619645399 656048266) (.lf 625756300 662159167)))) = true) ∧
    (evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 763164686 822388494) (.lf 917771325 1001666405)) (.spT (.lf 795026432 847072845) (.lf 956087821 1030408682))) (.spC (.spT (.lf 1072332276 1182435897) (.lf 1146209030 1269744788)) (.lf 1166717740 1285696008))) = true) ∧
    (evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1433076104 1622763894) (.lf 1461623437 1639892294)) (.spC (.lf 1736458613 1989682518) (.lf 1736458613 1989682518))) (.spT (.spC (.lf 1984321329 2322920169) (.lf 1984321329 2322920169)) (.spC (.lf 2214864886 2639917560) (.spT (.lf 2261002230 2665083384) (.lf 2315528182 2740580856))))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true) :=
  ⟨c4_B0d_sub_158, c4_B0d_sub_159, c4_B0d_sub_160, c4_B0d_sub_161, c4_B0d_sub_162, c4_B0d_sub_163, c4_B0d_sub_164, c4_B0d_bot_s2_0⟩
