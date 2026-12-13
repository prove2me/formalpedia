-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P03_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:07:14.475147+00:00
-- url     : https://prove2.me/submissions/b1afef9e-d60b-486c-be4b-ba97d0c010c0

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
import Definitions.hex_ce.hex_48.Def_YuHalf_Cert_Data_C4_B7_Base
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

private theorem c4_B7_sub_85_p0 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64816809 78717468) (.lf 75081914 91328883)) (.spT (.lf 65364931 78999278) (.lf 75375777 91365616))) (.spC (.spT (.lf 65620765 78987898) (.lf 75670792 91402637)) (.spT (.lf 65580852 78976329) (.lf 75966959 91439658)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_85_p1 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65569959 78995076) (.lf 76299588 91512977)) (.spT (.lf 65858531 79014606) (.lf 76635381 91587598))) (.spC (.spT (.lf 66149496 79034430) (.lf 76973959 91662970)) (.spT (.lf 66408398 79097978) (.lf 77275227 91775945)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_85_p2 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66698133 79078327) (.lf 77612373 91811607)) (.spT (.lf 67024764 79168002) (.lf 77992453 91963639))) (.spC (.spT (.lf 67353126 79219973) (.lf 78374547 92078297)) (.spT (.lf 67682643 79310440) (.lf 78757984 92231672)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_85_p3 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67980947 79368458) (.lf 79105102 92346639)) (.spT (.lf 68346615 79453378) (.lf 79530606 92501368))) (.spC (.spT (.lf 68681391 79545107) (.lf 79920164 92657009)) (.spT (.lf 68984100 79643869) (.lf 80272408 92813561)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_85 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 64816809 78717468) (.lf 75081914 91328883)) (.spT (.lf 65364931 78999278) (.lf 75375777 91365616))) (.spC (.spT (.lf 65620765 78987898) (.lf 75670792 91402637)) (.spT (.lf 65580852 78976329) (.lf 75966959 91439658)))) (.spC (.spC (.spT (.lf 65569959 78995076) (.lf 76299588 91512977)) (.spT (.lf 65858531 79014606) (.lf 76635381 91587598))) (.spC (.spT (.lf 66149496 79034430) (.lf 76973959 91662970)) (.spT (.lf 66408398 79097978) (.lf 77275227 91775945))))) (.spC (.spC (.spC (.spT (.lf 66698133 79078327) (.lf 77612373 91811607)) (.spT (.lf 67024764 79168002) (.lf 77992453 91963639))) (.spC (.spT (.lf 67353126 79219973) (.lf 78374547 92078297)) (.spT (.lf 67682643 79310440) (.lf 78757984 92231672)))) (.spC (.spC (.spT (.lf 67980947 79368458) (.lf 79105102 92346639)) (.spT (.lf 68346615 79453378) (.lf 79530606 92501368))) (.spC (.spT (.lf 68681391 79545107) (.lf 79920164 92657009)) (.spT (.lf 68984100 79643869) (.lf 80272408 92813561)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B7_sub_85_p0 c4_B7_sub_85_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B7_sub_85_p2 c4_B7_sub_85_p3))

private theorem c4_B7_sub_86_p0 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 116291602 141262939) (.lf 136562616 166334982)) (.spT (.lf 117008980 141528615) (.lf 138038243 166871573))) (.spC (.spT (.lf 118430133 142094711) (.lf 139393627 167414257)) (.spT (.lf 119434635 142644031) (.lf 140899845 167961972)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_86_p1 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 120711941 142914269) (.lf 142406713 168502975)) (.spT (.lf 122134871 143451966) (.lf 144085378 169342307))) (.spC (.spT (.lf 122888341 143878550) (.lf 145645441 170049215)) (.spT (.lf 125365046 144885758) (.lf 147217669 170763864)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_86 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 116291602 141262939) (.lf 136562616 166334982)) (.spT (.lf 117008980 141528615) (.lf 138038243 166871573))) (.spC (.spT (.lf 118430133 142094711) (.lf 139393627 167414257)) (.spT (.lf 119434635 142644031) (.lf 140899845 167961972)))) (.spC (.spC (.spT (.lf 120711941 142914269) (.lf 142406713 168502975)) (.spT (.lf 122134871 143451966) (.lf 144085378 169342307))) (.spC (.spT (.lf 122888341 143878550) (.lf 145645441 170049215)) (.spT (.lf 125365046 144885758) (.lf 147217669 170763864))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B7_sub_86_p0 c4_B7_sub_86_p1)

theorem c4_B7_sub_87 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 219129734 266948026) (.lf 259709315 316658012)) (.spT (.lf 224316237 268851945) (.lf 265856281 319219248))) (.spC (.spT (.lf 229195007 271434271) (.lf 271638527 322366495)) (.spT (.lf 235083416 274435095) (.lf 278617382 325587505)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_88 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 425779051 518790108) (.lf 425779051 518790108)) (.lf 583474996 715910039)) (.spT (.spC (.lf 445183537 528236095) (.lf 445183537 528236095)) (.lf 611481796 730686149))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_89 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 736520285 910931955) (.lf 812712039 1009346303)) (.lf 835559365 1019138014)) (.lf 1132048172 1400337909)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_90 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1418305412 1770728306) (.lf 1678934184 2122274091)) (.spT (.lf 2041830821 2616532038) (.lf 2153493445 2768074169))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_bot_s2_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B7_sub_92_p0 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16697624 19201448) (.lf 19518683 22479977)) (.spT (.lf 16681349 19166596) (.lf 19499659 22441929))) (.lf 30893533 35587745)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_92_p1 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16597055 19128620) (.lf 19490120 22402351)) (.spT (.lf 16656938 19169877) (.lf 19471123 22364358))) (.lf 30750080 35381564)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_92_p2 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16642007 19136350) (.lf 19453671 22327968)) (.spT (.lf 16633877 19023941) (.lf 19444167 22289954))) (.lf 30788094 35270734)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_92_p3 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16685378 19066734) (.lf 19415712 22252124)) (.spT (.lf 16525615 18964030) (.lf 19406227 22223669))) (.lf 30679090 35160151)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_92_p4 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16583916 18923001) (.lf 19385765 22179204)) (.spT (.lf 16635297 18956161) (.lf 19357437 22131991))) (.lf 30668208 35062129)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_92_p5 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16551597 18856920) (.lf 19347985 22106777)) (.spT (.lf 16543527 18896312) (.lf 19338552 22069043))) (.lf 30638288 34958266)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_92_p6 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16528686 18862896) (.lf 19321204 22032781)) (.spT (.lf 16520612 18836128) (.lf 19311765 22004464))) (.lf 30529756 34848162)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_92_p7 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16421109 18793677) (.lf 19283504 21957377)) (.spT (.lf 16413087 18757541) (.lf 19274084 21919695))) (.lf 30470186 34689735)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_92_p8 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16395833 18732721) (.lf 19253822 21891551)) (.spT (.lf 16387843 18696728) (.lf 19244440 21854019))) (.lf 30425794 34595977)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_92_p9 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16438905 18675797) (.lf 19216254 21828464)) (.spT (.lf 16363841 18638338) (.lf 19216254 21791005))) (.lf 30414857 34498735)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_92_p10 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16339894 18603809) (.lf 19188133 21751862)) (.spT (.lf 16323968 18569473) (.lf 19169431 21714458))) (.lf 30370348 34392635)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_92_p11 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16315971 18533061) (.lf 19160039 21676505)) (.spT (.lf 16300068 18517450) (.lf 19141364 21657830))) (.lf 30325882 34250481)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_92_p12 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16292097 18481066) (.lf 19132004 21619910)) (.spT (.lf 16276218 18446830) (.lf 19113357 21582616))) (.lf 30281509 34156840)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_92_p13 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16276183 18418314) (.lf 19113316 21554092)) (.spT (.lf 16252399 18394966) (.lf 19085386 21526163))) (.lf 30237195 34063366)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_92_p14 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16244432 18358643) (.lf 19076031 21488305)) (.spT (.lf 16236516 18332280) (.lf 19066734 21460416))) (.lf 30192916 33969964)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_92_p15 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16220648 18300268) (.lf 19048101 21425347)) (.spT (.lf 16212744 18273943) (.lf 19038818 21397499))) (.lf 30148710 33888731)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_92 :
    evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16697624 19201448) (.lf 19518683 22479977)) (.spT (.lf 16681349 19166596) (.lf 19499659 22441929))) (.lf 30893533 35587745)) (.spT (.spC (.spT (.lf 16597055 19128620) (.lf 19490120 22402351)) (.spT (.lf 16656938 19169877) (.lf 19471123 22364358))) (.lf 30750080 35381564))) (.spC (.spT (.spC (.spT (.lf 16642007 19136350) (.lf 19453671 22327968)) (.spT (.lf 16633877 19023941) (.lf 19444167 22289954))) (.lf 30788094 35270734)) (.spT (.spC (.spT (.lf 16685378 19066734) (.lf 19415712 22252124)) (.spT (.lf 16525615 18964030) (.lf 19406227 22223669))) (.lf 30679090 35160151)))) (.spC (.spC (.spT (.spC (.spT (.lf 16583916 18923001) (.lf 19385765 22179204)) (.spT (.lf 16635297 18956161) (.lf 19357437 22131991))) (.lf 30668208 35062129)) (.spT (.spC (.spT (.lf 16551597 18856920) (.lf 19347985 22106777)) (.spT (.lf 16543527 18896312) (.lf 19338552 22069043))) (.lf 30638288 34958266))) (.spC (.spT (.spC (.spT (.lf 16528686 18862896) (.lf 19321204 22032781)) (.spT (.lf 16520612 18836128) (.lf 19311765 22004464))) (.lf 30529756 34848162)) (.spT (.spC (.spT (.lf 16421109 18793677) (.lf 19283504 21957377)) (.spT (.lf 16413087 18757541) (.lf 19274084 21919695))) (.lf 30470186 34689735))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16395833 18732721) (.lf 19253822 21891551)) (.spT (.lf 16387843 18696728) (.lf 19244440 21854019))) (.lf 30425794 34595977)) (.spT (.spC (.spT (.lf 16438905 18675797) (.lf 19216254 21828464)) (.spT (.lf 16363841 18638338) (.lf 19216254 21791005))) (.lf 30414857 34498735))) (.spC (.spT (.spC (.spT (.lf 16339894 18603809) (.lf 19188133 21751862)) (.spT (.lf 16323968 18569473) (.lf 19169431 21714458))) (.lf 30370348 34392635)) (.spT (.spC (.spT (.lf 16315971 18533061) (.lf 19160039 21676505)) (.spT (.lf 16300068 18517450) (.lf 19141364 21657830))) (.lf 30325882 34250481)))) (.spC (.spC (.spT (.spC (.spT (.lf 16292097 18481066) (.lf 19132004 21619910)) (.spT (.lf 16276218 18446830) (.lf 19113357 21582616))) (.lf 30281509 34156840)) (.spT (.spC (.spT (.lf 16276183 18418314) (.lf 19113316 21554092)) (.spT (.lf 16252399 18394966) (.lf 19085386 21526163))) (.lf 30237195 34063366))) (.spC (.spT (.spC (.spT (.lf 16244432 18358643) (.lf 19076031 21488305)) (.spT (.lf 16236516 18332280) (.lf 19066734 21460416))) (.lf 30192916 33969964)) (.spT (.spC (.spT (.lf 16220648 18300268) (.lf 19048101 21425347)) (.spT (.lf 16212744 18273943) (.lf 19038818 21397499))) (.lf 30148710 33888731)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩) (by decide +kernel) c4_B7_sub_92_p0 c4_B7_sub_92_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩) (by decide +kernel) c4_B7_sub_92_p2 c4_B7_sub_92_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩) (by decide +kernel) c4_B7_sub_92_p4 c4_B7_sub_92_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩) (by decide +kernel) c4_B7_sub_92_p6 c4_B7_sub_92_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩) (by decide +kernel) c4_B7_sub_92_p8 c4_B7_sub_92_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩) (by decide +kernel) c4_B7_sub_92_p10 c4_B7_sub_92_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩) (by decide +kernel) c4_B7_sub_92_p12 c4_B7_sub_92_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩) (by decide +kernel) c4_B7_sub_92_p14 c4_B7_sub_92_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 64816809 78717468) (.lf 75081914 91328883)) (.spT (.lf 65364931 78999278) (.lf 75375777 91365616))) (.spC (.spT (.lf 65620765 78987898) (.lf 75670792 91402637)) (.spT (.lf 65580852 78976329) (.lf 75966959 91439658)))) (.spC (.spC (.spT (.lf 65569959 78995076) (.lf 76299588 91512977)) (.spT (.lf 65858531 79014606) (.lf 76635381 91587598))) (.spC (.spT (.lf 66149496 79034430) (.lf 76973959 91662970)) (.spT (.lf 66408398 79097978) (.lf 77275227 91775945))))) (.spC (.spC (.spC (.spT (.lf 66698133 79078327) (.lf 77612373 91811607)) (.spT (.lf 67024764 79168002) (.lf 77992453 91963639))) (.spC (.spT (.lf 67353126 79219973) (.lf 78374547 92078297)) (.spT (.lf 67682643 79310440) (.lf 78757984 92231672)))) (.spC (.spC (.spT (.lf 67980947 79368458) (.lf 79105102 92346639)) (.spT (.lf 68346615 79453378) (.lf 79530606 92501368))) (.spC (.spT (.lf 68681391 79545107) (.lf 79920164 92657009)) (.spT (.lf 68984100 79643869) (.lf 80272408 92813561)))))) = true) ∧
    (evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 116291602 141262939) (.lf 136562616 166334982)) (.spT (.lf 117008980 141528615) (.lf 138038243 166871573))) (.spC (.spT (.lf 118430133 142094711) (.lf 139393627 167414257)) (.spT (.lf 119434635 142644031) (.lf 140899845 167961972)))) (.spC (.spC (.spT (.lf 120711941 142914269) (.lf 142406713 168502975)) (.spT (.lf 122134871 143451966) (.lf 144085378 169342307))) (.spC (.spT (.lf 122888341 143878550) (.lf 145645441 170049215)) (.spT (.lf 125365046 144885758) (.lf 147217669 170763864))))) = true) ∧
    (evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 219129734 266948026) (.lf 259709315 316658012)) (.spT (.lf 224316237 268851945) (.lf 265856281 319219248))) (.spC (.spT (.lf 229195007 271434271) (.lf 271638527 322366495)) (.spT (.lf 235083416 274435095) (.lf 278617382 325587505)))) = true) ∧
    (evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 425779051 518790108) (.lf 425779051 518790108)) (.lf 583474996 715910039)) (.spT (.spC (.lf 445183537 528236095) (.lf 445183537 528236095)) (.lf 611481796 730686149))) = true) ∧
    (evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 736520285 910931955) (.lf 812712039 1009346303)) (.lf 835559365 1019138014)) (.lf 1132048172 1400337909)) = true) ∧
    (evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1418305412 1770728306) (.lf 1678934184 2122274091)) (.spT (.lf 2041830821 2616532038) (.lf 2153493445 2768074169))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true) ∧
    (evalC4Tree fn4_B7_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16697624 19201448) (.lf 19518683 22479977)) (.spT (.lf 16681349 19166596) (.lf 19499659 22441929))) (.lf 30893533 35587745)) (.spT (.spC (.spT (.lf 16597055 19128620) (.lf 19490120 22402351)) (.spT (.lf 16656938 19169877) (.lf 19471123 22364358))) (.lf 30750080 35381564))) (.spC (.spT (.spC (.spT (.lf 16642007 19136350) (.lf 19453671 22327968)) (.spT (.lf 16633877 19023941) (.lf 19444167 22289954))) (.lf 30788094 35270734)) (.spT (.spC (.spT (.lf 16685378 19066734) (.lf 19415712 22252124)) (.spT (.lf 16525615 18964030) (.lf 19406227 22223669))) (.lf 30679090 35160151)))) (.spC (.spC (.spT (.spC (.spT (.lf 16583916 18923001) (.lf 19385765 22179204)) (.spT (.lf 16635297 18956161) (.lf 19357437 22131991))) (.lf 30668208 35062129)) (.spT (.spC (.spT (.lf 16551597 18856920) (.lf 19347985 22106777)) (.spT (.lf 16543527 18896312) (.lf 19338552 22069043))) (.lf 30638288 34958266))) (.spC (.spT (.spC (.spT (.lf 16528686 18862896) (.lf 19321204 22032781)) (.spT (.lf 16520612 18836128) (.lf 19311765 22004464))) (.lf 30529756 34848162)) (.spT (.spC (.spT (.lf 16421109 18793677) (.lf 19283504 21957377)) (.spT (.lf 16413087 18757541) (.lf 19274084 21919695))) (.lf 30470186 34689735))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16395833 18732721) (.lf 19253822 21891551)) (.spT (.lf 16387843 18696728) (.lf 19244440 21854019))) (.lf 30425794 34595977)) (.spT (.spC (.spT (.lf 16438905 18675797) (.lf 19216254 21828464)) (.spT (.lf 16363841 18638338) (.lf 19216254 21791005))) (.lf 30414857 34498735))) (.spC (.spT (.spC (.spT (.lf 16339894 18603809) (.lf 19188133 21751862)) (.spT (.lf 16323968 18569473) (.lf 19169431 21714458))) (.lf 30370348 34392635)) (.spT (.spC (.spT (.lf 16315971 18533061) (.lf 19160039 21676505)) (.spT (.lf 16300068 18517450) (.lf 19141364 21657830))) (.lf 30325882 34250481)))) (.spC (.spC (.spT (.spC (.spT (.lf 16292097 18481066) (.lf 19132004 21619910)) (.spT (.lf 16276218 18446830) (.lf 19113357 21582616))) (.lf 30281509 34156840)) (.spT (.spC (.spT (.lf 16276183 18418314) (.lf 19113316 21554092)) (.spT (.lf 16252399 18394966) (.lf 19085386 21526163))) (.lf 30237195 34063366))) (.spC (.spT (.spC (.spT (.lf 16244432 18358643) (.lf 19076031 21488305)) (.spT (.lf 16236516 18332280) (.lf 19066734 21460416))) (.lf 30192916 33969964)) (.spT (.spC (.spT (.lf 16220648 18300268) (.lf 19048101 21425347)) (.spT (.lf 16212744 18273943) (.lf 19038818 21397499))) (.lf 30148710 33888731)))))) = true) :=
  ⟨c4_B7_sub_85, c4_B7_sub_86, c4_B7_sub_87, c4_B7_sub_88, c4_B7_sub_89, c4_B7_sub_90, c4_B7_bot_s2_0, c4_B7_sub_92⟩
