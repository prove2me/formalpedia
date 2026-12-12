-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P03_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:28:43.653163+00:00
-- url     : https://prove2.me/submissions/71b15a7f-43df-40a8-8687-09967ce3efe9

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
import Definitions.hex_f8.hex_aa.Def_YuHalf_Cert_Data_C4_B8_Base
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

private theorem c4_B8_sub_84_p0 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64465408 79877665) (.lf 74674861 92712407)) (.spT (.lf 64717842 80120247) (.lf 74967274 92712407))) (.spC (.spT (.lf 65002619 80101533) (.lf 75297152 92749102)) (.spT (.lf 65288975 80082673) (.lf 75628857 92785958)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_84_p1 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65576397 80062815) (.lf 75961799 92822023)) (.spT (.lf 65865138 80080961) (.lf 76296269 92896350))) (.spC (.spT (.lf 66155580 80061686) (.lf 76632708 92933586)) (.spT (.lf 66178426 80073695) (.lf 77007623 93008569)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_84_p2 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66736365 80098339) (.lf 77305473 93083242)) (.spT (.lf 66759730 80186181) (.lf 77684050 93234673))) (.spC (.spT (.lf 67391285 80198429) (.lf 78064113 93310760)) (.spT (.lf 67414880 80248903) (.lf 78446406 93425448)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_84_p3 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67744734 80608187) (.lf 78830235 93541272)) (.spT (.lf 68142842 80686602) (.lf 79293488 93695690))) (.spC (.spT (.lf 68443051 80745481) (.lf 79642823 93811882)) (.spT (.lf 68811564 80870045) (.lf 80071638 94006798)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_84 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 64465408 79877665) (.lf 74674861 92712407)) (.spT (.lf 64717842 80120247) (.lf 74967274 92712407))) (.spC (.spT (.lf 65002619 80101533) (.lf 75297152 92749102)) (.spT (.lf 65288975 80082673) (.lf 75628857 92785958)))) (.spC (.spC (.spT (.lf 65576397 80062815) (.lf 75961799 92822023)) (.spT (.lf 65865138 80080961) (.lf 76296269 92896350))) (.spC (.spT (.lf 66155580 80061686) (.lf 76632708 92933586)) (.spT (.lf 66178426 80073695) (.lf 77007623 93008569))))) (.spC (.spC (.spC (.spT (.lf 66736365 80098339) (.lf 77305473 93083242)) (.spT (.lf 66759730 80186181) (.lf 77684050 93234673))) (.spC (.spT (.lf 67391285 80198429) (.lf 78064113 93310760)) (.spT (.lf 67414880 80248903) (.lf 78446406 93425448)))) (.spC (.spC (.spT (.lf 67744734 80608187) (.lf 78830235 93541272)) (.spT (.lf 68142842 80686602) (.lf 79293488 93695690))) (.spC (.spT (.lf 68443051 80745481) (.lf 79642823 93811882)) (.spT (.lf 68811564 80870045) (.lf 80071638 94006798)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B8_sub_84_p0 c4_B8_sub_84_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B8_sub_84_p2 c4_B8_sub_84_p3))

private theorem c4_B8_sub_85_p0 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 115507719 143579292) (.lf 135953913 168805115)) (.spT (.lf 116967379 144054803) (.lf 137356188 169272540))) (.spC (.spT (.lf 118172719 144264995) (.lf 138771634 169742599)) (.spT (.lf 119448382 144534703) (.lf 140269659 170287336)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_85_p1 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 120295006 144915972) (.lf 141914846 170970650)) (.spT (.lf 121713022 145305872) (.lf 143587712 171667678))) (.spC (.spT (.lf 123030852 146155497) (.lf 145142387 172235770)) (.spT (.lf 124479694 146702986) (.lf 146851621 173090386)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_85 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 115507719 143579292) (.lf 135953913 168805115)) (.spT (.lf 116967379 144054803) (.lf 137356188 169272540))) (.spC (.spT (.lf 118172719 144264995) (.lf 138771634 169742599)) (.spT (.lf 119448382 144534703) (.lf 140269659 170287336)))) (.spC (.spC (.spT (.lf 120295006 144915972) (.lf 141914846 170970650)) (.spT (.lf 121713022 145305872) (.lf 143587712 171667678))) (.spC (.spT (.lf 123030852 146155497) (.lf 145142387 172235770)) (.spT (.lf 124479694 146702986) (.lf 146851621 173090386))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B8_sub_85_p0 c4_B8_sub_85_p1)

theorem c4_B8_sub_86 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 218032105 270992930) (.lf 258408420 321463325)) (.spT (.lf 223202826 272866120) (.lf 264536683 324016767))) (.spC (.spT (.lf 228497646 274796379) (.lf 270812024 326631493)) (.spT (.lf 233825620 277218375) (.lf 277769646 329842703)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_87 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 423726475 526278034) (.lf 423726475 526278034)) (.lf 580662206 726371091)) (.spT (.spC (.lf 442517877 534002952) (.lf 442517877 534002952)) (.lf 612080802 738719166))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_88 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 736071570 924139247) (.lf 812216905 1022493638)) (.lf 835050312 1030648426)) (.lf 1131358487 1419312396)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_89 :
    evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1414367117 1786640465) (.lf 1680316489 2149298700)) (.spT (.lf 2045458685 2639190913) (.lf 2157319707 2791002300))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_bot_s2_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B8_sub_91_p0 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16580879 19413241) (.lf 19471124 22759840)) (.spT (.lf 16564719 19378547) (.lf 19452147 22721885))) (.lf 30818258 36031965)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_91_p1 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16548527 19337846) (.lf 19433132 22677915)) (.spT (.lf 16548527 19299965) (.lf 19433132 22640034))) (.lf 30758125 35822935)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_91_p2 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16524289 19270577) (.lf 19404670 22605754)) (.spT (.lf 16508184 19226545) (.lf 19385757 22558472))) (.lf 30713076 35703152)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_91_p3 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16492047 19201574) (.lf 19366807 22530244)) (.spT (.lf 16475973 19157628) (.lf 19347931 22483054))) (.lf 30653148 35592648)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_91_p4 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16475988 19126773) (.lf 19347949 22452202)) (.spT (.lf 16451924 19084532) (.lf 19319691 22405104))) (.lf 30593482 35567772)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_91_p5 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16443887 19057647) (.lf 19310253 22376597)) (.spT (.lf 16487116 19082938) (.lf 19272611 22320134))) (.lf 30466299 35378803)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_91_p6 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16487053 19054769) (.lf 19272537 22291953)) (.spT (.lf 16411770 19017201) (.lf 19272537 22254385))) (.lf 30503941 35171618)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_91_p7 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16387753 18990677) (.lf 19244333 22223124)) (.spT (.lf 16446880 18956314) (.lf 19225577 22185611))) (.lf 30459301 35065184)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_91_p8 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16363796 18923355) (.lf 19216201 22151076)) (.spT (.lf 16347847 18889042) (.lf 19197472 22113617))) (.lf 30414773 34958849)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_91_p9 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16339849 18856005) (.lf 19188080 22079003)) (.spT (.lf 16323923 18821743) (.lf 19169378 22041599))) (.lf 30273543 34864822)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_91_p10 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16384136 18784173) (.lf 19152232 22001149)) (.spT (.lf 16384136 18756090) (.lf 19152232 21973067))) (.lf 30325841 34758953)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_91_p11 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16366783 18724954) (.lf 19131947 21938523)) (.spT (.lf 16350838 18690809) (.lf 19113309 21901247))) (.lf 30218473 34662091)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_91_p12 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16344151 18660461) (.lf 19105492 21869586)) (.spT (.lf 16328182 18626263) (.lf 19086825 21832253))) (.lf 30188905 34571371)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_91_p13 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16320233 18596881) (.lf 19077533 21801311)) (.spT (.lf 16312260 18635653) (.lf 19068213 21764032))) (.lf 30144726 34465868)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_91_p14 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16362730 18605342) (.lf 19040267 21729136)) (.spT (.lf 16280393 18578951) (.lf 19030961 21701218))) (.lf 30100548 34336431)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_91_p15 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16198163 18541774) (.lf 19021696 21662521)) (.spT (.lf 16190250 18515421) (.lf 19012403 21634644))) (.lf 30056498 34231307)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_91 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16580879 19413241) (.lf 19471124 22759840)) (.spT (.lf 16564719 19378547) (.lf 19452147 22721885))) (.lf 30818258 36031965)) (.spT (.spC (.spT (.lf 16548527 19337846) (.lf 19433132 22677915)) (.spT (.lf 16548527 19299965) (.lf 19433132 22640034))) (.lf 30758125 35822935))) (.spC (.spT (.spC (.spT (.lf 16524289 19270577) (.lf 19404670 22605754)) (.spT (.lf 16508184 19226545) (.lf 19385757 22558472))) (.lf 30713076 35703152)) (.spT (.spC (.spT (.lf 16492047 19201574) (.lf 19366807 22530244)) (.spT (.lf 16475973 19157628) (.lf 19347931 22483054))) (.lf 30653148 35592648)))) (.spC (.spC (.spT (.spC (.spT (.lf 16475988 19126773) (.lf 19347949 22452202)) (.spT (.lf 16451924 19084532) (.lf 19319691 22405104))) (.lf 30593482 35567772)) (.spT (.spC (.spT (.lf 16443887 19057647) (.lf 19310253 22376597)) (.spT (.lf 16487116 19082938) (.lf 19272611 22320134))) (.lf 30466299 35378803))) (.spC (.spT (.spC (.spT (.lf 16487053 19054769) (.lf 19272537 22291953)) (.spT (.lf 16411770 19017201) (.lf 19272537 22254385))) (.lf 30503941 35171618)) (.spT (.spC (.spT (.lf 16387753 18990677) (.lf 19244333 22223124)) (.spT (.lf 16446880 18956314) (.lf 19225577 22185611))) (.lf 30459301 35065184))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16363796 18923355) (.lf 19216201 22151076)) (.spT (.lf 16347847 18889042) (.lf 19197472 22113617))) (.lf 30414773 34958849)) (.spT (.spC (.spT (.lf 16339849 18856005) (.lf 19188080 22079003)) (.spT (.lf 16323923 18821743) (.lf 19169378 22041599))) (.lf 30273543 34864822))) (.spC (.spT (.spC (.spT (.lf 16384136 18784173) (.lf 19152232 22001149)) (.spT (.lf 16384136 18756090) (.lf 19152232 21973067))) (.lf 30325841 34758953)) (.spT (.spC (.spT (.lf 16366783 18724954) (.lf 19131947 21938523)) (.spT (.lf 16350838 18690809) (.lf 19113309 21901247))) (.lf 30218473 34662091)))) (.spC (.spC (.spT (.spC (.spT (.lf 16344151 18660461) (.lf 19105492 21869586)) (.spT (.lf 16328182 18626263) (.lf 19086825 21832253))) (.lf 30188905 34571371)) (.spT (.spC (.spT (.lf 16320233 18596881) (.lf 19077533 21801311)) (.spT (.lf 16312260 18635653) (.lf 19068213 21764032))) (.lf 30144726 34465868))) (.spC (.spT (.spC (.spT (.lf 16362730 18605342) (.lf 19040267 21729136)) (.spT (.lf 16280393 18578951) (.lf 19030961 21701218))) (.lf 30100548 34336431)) (.spT (.spC (.spT (.lf 16198163 18541774) (.lf 19021696 21662521)) (.spT (.lf 16190250 18515421) (.lf 19012403 21634644))) (.lf 30056498 34231307)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩) (by decide +kernel) c4_B8_sub_91_p0 c4_B8_sub_91_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩) (by decide +kernel) c4_B8_sub_91_p2 c4_B8_sub_91_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩) (by decide +kernel) c4_B8_sub_91_p4 c4_B8_sub_91_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩) (by decide +kernel) c4_B8_sub_91_p6 c4_B8_sub_91_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩) (by decide +kernel) c4_B8_sub_91_p8 c4_B8_sub_91_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩) (by decide +kernel) c4_B8_sub_91_p10 c4_B8_sub_91_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩) (by decide +kernel) c4_B8_sub_91_p12 c4_B8_sub_91_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩) (by decide +kernel) c4_B8_sub_91_p14 c4_B8_sub_91_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 64465408 79877665) (.lf 74674861 92712407)) (.spT (.lf 64717842 80120247) (.lf 74967274 92712407))) (.spC (.spT (.lf 65002619 80101533) (.lf 75297152 92749102)) (.spT (.lf 65288975 80082673) (.lf 75628857 92785958)))) (.spC (.spC (.spT (.lf 65576397 80062815) (.lf 75961799 92822023)) (.spT (.lf 65865138 80080961) (.lf 76296269 92896350))) (.spC (.spT (.lf 66155580 80061686) (.lf 76632708 92933586)) (.spT (.lf 66178426 80073695) (.lf 77007623 93008569))))) (.spC (.spC (.spC (.spT (.lf 66736365 80098339) (.lf 77305473 93083242)) (.spT (.lf 66759730 80186181) (.lf 77684050 93234673))) (.spC (.spT (.lf 67391285 80198429) (.lf 78064113 93310760)) (.spT (.lf 67414880 80248903) (.lf 78446406 93425448)))) (.spC (.spC (.spT (.lf 67744734 80608187) (.lf 78830235 93541272)) (.spT (.lf 68142842 80686602) (.lf 79293488 93695690))) (.spC (.spT (.lf 68443051 80745481) (.lf 79642823 93811882)) (.spT (.lf 68811564 80870045) (.lf 80071638 94006798)))))) = true) ∧
    (evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 115507719 143579292) (.lf 135953913 168805115)) (.spT (.lf 116967379 144054803) (.lf 137356188 169272540))) (.spC (.spT (.lf 118172719 144264995) (.lf 138771634 169742599)) (.spT (.lf 119448382 144534703) (.lf 140269659 170287336)))) (.spC (.spC (.spT (.lf 120295006 144915972) (.lf 141914846 170970650)) (.spT (.lf 121713022 145305872) (.lf 143587712 171667678))) (.spC (.spT (.lf 123030852 146155497) (.lf 145142387 172235770)) (.spT (.lf 124479694 146702986) (.lf 146851621 173090386))))) = true) ∧
    (evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 218032105 270992930) (.lf 258408420 321463325)) (.spT (.lf 223202826 272866120) (.lf 264536683 324016767))) (.spC (.spT (.lf 228497646 274796379) (.lf 270812024 326631493)) (.spT (.lf 233825620 277218375) (.lf 277769646 329842703)))) = true) ∧
    (evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 423726475 526278034) (.lf 423726475 526278034)) (.lf 580662206 726371091)) (.spT (.spC (.lf 442517877 534002952) (.lf 442517877 534002952)) (.lf 612080802 738719166))) = true) ∧
    (evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 736071570 924139247) (.lf 812216905 1022493638)) (.lf 835050312 1030648426)) (.lf 1131358487 1419312396)) = true) ∧
    (evalC4Tree fn4_B8_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1414367117 1786640465) (.lf 1680316489 2149298700)) (.spT (.lf 2045458685 2639190913) (.lf 2157319707 2791002300))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true) ∧
    (evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16580879 19413241) (.lf 19471124 22759840)) (.spT (.lf 16564719 19378547) (.lf 19452147 22721885))) (.lf 30818258 36031965)) (.spT (.spC (.spT (.lf 16548527 19337846) (.lf 19433132 22677915)) (.spT (.lf 16548527 19299965) (.lf 19433132 22640034))) (.lf 30758125 35822935))) (.spC (.spT (.spC (.spT (.lf 16524289 19270577) (.lf 19404670 22605754)) (.spT (.lf 16508184 19226545) (.lf 19385757 22558472))) (.lf 30713076 35703152)) (.spT (.spC (.spT (.lf 16492047 19201574) (.lf 19366807 22530244)) (.spT (.lf 16475973 19157628) (.lf 19347931 22483054))) (.lf 30653148 35592648)))) (.spC (.spC (.spT (.spC (.spT (.lf 16475988 19126773) (.lf 19347949 22452202)) (.spT (.lf 16451924 19084532) (.lf 19319691 22405104))) (.lf 30593482 35567772)) (.spT (.spC (.spT (.lf 16443887 19057647) (.lf 19310253 22376597)) (.spT (.lf 16487116 19082938) (.lf 19272611 22320134))) (.lf 30466299 35378803))) (.spC (.spT (.spC (.spT (.lf 16487053 19054769) (.lf 19272537 22291953)) (.spT (.lf 16411770 19017201) (.lf 19272537 22254385))) (.lf 30503941 35171618)) (.spT (.spC (.spT (.lf 16387753 18990677) (.lf 19244333 22223124)) (.spT (.lf 16446880 18956314) (.lf 19225577 22185611))) (.lf 30459301 35065184))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16363796 18923355) (.lf 19216201 22151076)) (.spT (.lf 16347847 18889042) (.lf 19197472 22113617))) (.lf 30414773 34958849)) (.spT (.spC (.spT (.lf 16339849 18856005) (.lf 19188080 22079003)) (.spT (.lf 16323923 18821743) (.lf 19169378 22041599))) (.lf 30273543 34864822))) (.spC (.spT (.spC (.spT (.lf 16384136 18784173) (.lf 19152232 22001149)) (.spT (.lf 16384136 18756090) (.lf 19152232 21973067))) (.lf 30325841 34758953)) (.spT (.spC (.spT (.lf 16366783 18724954) (.lf 19131947 21938523)) (.spT (.lf 16350838 18690809) (.lf 19113309 21901247))) (.lf 30218473 34662091)))) (.spC (.spC (.spT (.spC (.spT (.lf 16344151 18660461) (.lf 19105492 21869586)) (.spT (.lf 16328182 18626263) (.lf 19086825 21832253))) (.lf 30188905 34571371)) (.spT (.spC (.spT (.lf 16320233 18596881) (.lf 19077533 21801311)) (.spT (.lf 16312260 18635653) (.lf 19068213 21764032))) (.lf 30144726 34465868))) (.spC (.spT (.spC (.spT (.lf 16362730 18605342) (.lf 19040267 21729136)) (.spT (.lf 16280393 18578951) (.lf 19030961 21701218))) (.lf 30100548 34336431)) (.spT (.spC (.spT (.lf 16198163 18541774) (.lf 19021696 21662521)) (.spT (.lf 16190250 18515421) (.lf 19012403 21634644))) (.lf 30056498 34231307)))))) = true) :=
  ⟨c4_B8_sub_84, c4_B8_sub_85, c4_B8_sub_86, c4_B8_sub_87, c4_B8_sub_88, c4_B8_sub_89, c4_B8_bot_s2_0, c4_B8_sub_91⟩
