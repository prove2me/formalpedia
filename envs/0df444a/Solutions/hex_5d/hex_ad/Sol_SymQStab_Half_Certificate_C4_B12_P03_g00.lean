-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P03_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:46:20.383069+00:00
-- url     : https://prove2.me/submissions/422d43f3-8c8a-43fe-9790-02d46149fc09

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

private theorem c4_B12_sub_84_p0 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 108856458 141739161) (.lf 127831437 166706239)) (.spT (.lf 110193104 141746519) (.lf 129401076 167020167))) (.spC (.spT (.lf 111438034 142289074) (.lf 130863012 167337073)) (.spT (.lf 112234436 142379460) (.lf 132405602 167722720)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_84_p1 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 113554296 142593718) (.lf 133962672 168235011)) (.spT (.lf 114892854 143215706) (.lf 135541800 168629793))) (.spC (.spT (.lf 116474585 143532260) (.lf 137407805 169296224)) (.spT (.lf 117847566 143768472) (.lf 139027543 169836136)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_84 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 108856458 141739161) (.lf 127831437 166706239)) (.spT (.lf 110193104 141746519) (.lf 129401076 167020167))) (.spC (.spT (.lf 111438034 142289074) (.lf 130863012 167337073)) (.spT (.lf 112234436 142379460) (.lf 132405602 167722720)))) (.spC (.spC (.spT (.lf 113554296 142593718) (.lf 133962672 168235011)) (.spT (.lf 114892854 143215706) (.lf 135541800 168629793))) (.spC (.spT (.lf 116474585 143532260) (.lf 137407805 169296224)) (.spT (.lf 117847566 143768472) (.lf 139027543 169836136))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B12_sub_84_p0 c4_B12_sub_84_p1)

theorem c4_B12_sub_85 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 205311772 266677173) (.lf 243332471 317054599)) (.spT (.lf 210586581 268768875) (.lf 249584096 318978176))) (.spC (.spT (.lf 215993117 270178037) (.lf 255991843 321176411)) (.spT (.lf 221553336 272678947) (.lf 262581732 323964441)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_86 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 398838890 517511822) (.lf 398838890 517511822)) (.lf 548403473 715084791)) (.spT (.spC (.lf 419313272 525298168) (.lf 419313272 525298168)) (.lf 577287109 726178480))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_87 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 692594373 910667795) (.lf 764242067 1007690714)) (.lf 784152181 1013816903)) (.lf 1070948580 1395001990)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_88 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1338823513 1762024971) (.lf 1590568105 2111034519)) (.spT (.lf 1946239636 2608201350) (.lf 2052674617 2760251322))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_bot_s2_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B12_sub_90_p0 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15783942 19105862) (.lf 18450635 22349138)) (.spT (.lf 15696563 18992083) (.lf 18432661 22304202))) (.lf 29188837 35318333)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_90_p1 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15688876 18955230) (.lf 18423634 22265727)) (.spT (.lf 15673592 18913585) (.lf 18405686 22220857))) (.lf 29146121 35215943)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_90_p2 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15658253 18881970) (.lf 18387673 22186005)) (.spT (.lf 15650622 18838776) (.lf 18378712 22141201))) (.lf 29103406 35090359)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_90_p3 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15635353 18800466) (.lf 18360781 22099669)) (.spT (.lf 15627730 18766266) (.lf 18351829 22063861))) (.lf 29075012 34898838)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_90_p4 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15612364 18860014) (.lf 18333785 22011133)) (.spT (.lf 15668694 18755800) (.lf 18315916 21975394))) (.lf 29018114 34874600)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_90_p5 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15597117 18798007) (.lf 18315881 21946049)) (.spT (.lf 15581915 18765372) (.lf 18298029 21910346))) (.lf 28989776 34764317)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_90_p6 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15566754 18712958) (.lf 18280225 21854872)) (.spT (.lf 15551582 18680386) (.lf 18262408 21819238))) (.lf 28933342 34648186)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_90_p7 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15551560 18654029) (.lf 18262382 21792876)) (.spT (.lf 15592443 18606749) (.lf 18226783 21739478))) (.lf 28905100 34365682)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_90_p8 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15528826 18573423) (.lf 18235685 21707681)) (.spT (.lf 15513690 18532043) (.lf 18217912 21663247))) (.lf 28862845 34253220)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_90_p9 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15506101 18504265) (.lf 18208999 21633937)) (.spT (.lf 15490987 18471820) (.lf 18191251 21598442))) (.lf 28820607 34244028)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_90_p10 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15483420 18438428) (.lf 18182364 21563522)) (.spT (.lf 15475871 18395626) (.lf 18173499 21519196))) (.lf 28700787 34043016)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_90_p11 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15468299 18367863) (.lf 18164608 21489905)) (.spT (.lf 15453223 18335498) (.lf 18146904 21454497))) (.lf 28750347 33942285)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_90_p12 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15453234 18297649) (.lf 18146917 21416650)) (.spT (.lf 15438180 18265330) (.lf 18129238 21381293))) (.lf 28708355 33842003)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_90_p13 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15423122 18235631) (.lf 18111556 21348555)) (.spT (.lf 15423122 18200291) (.lf 18111556 21313215))) (.lf 28694344 33759008)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_90_p14 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15408056 18165270) (.lf 18093864 21275153)) (.spT (.lf 15400544 18131499) (.lf 18085042 21239865))) (.lf 28652339 33658618)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_90_p15 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15392998 18103769) (.lf 18076182 21210613)) (.spT (.lf 15385497 18070047) (.lf 18067373 21175376))) (.lf 28610388 33558328)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_90 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15783942 19105862) (.lf 18450635 22349138)) (.spT (.lf 15696563 18992083) (.lf 18432661 22304202))) (.lf 29188837 35318333)) (.spT (.spC (.spT (.lf 15688876 18955230) (.lf 18423634 22265727)) (.spT (.lf 15673592 18913585) (.lf 18405686 22220857))) (.lf 29146121 35215943))) (.spC (.spT (.spC (.spT (.lf 15658253 18881970) (.lf 18387673 22186005)) (.spT (.lf 15650622 18838776) (.lf 18378712 22141201))) (.lf 29103406 35090359)) (.spT (.spC (.spT (.lf 15635353 18800466) (.lf 18360781 22099669)) (.spT (.lf 15627730 18766266) (.lf 18351829 22063861))) (.lf 29075012 34898838)))) (.spC (.spC (.spT (.spC (.spT (.lf 15612364 18860014) (.lf 18333785 22011133)) (.spT (.lf 15668694 18755800) (.lf 18315916 21975394))) (.lf 29018114 34874600)) (.spT (.spC (.spT (.lf 15597117 18798007) (.lf 18315881 21946049)) (.spT (.lf 15581915 18765372) (.lf 18298029 21910346))) (.lf 28989776 34764317))) (.spC (.spT (.spC (.spT (.lf 15566754 18712958) (.lf 18280225 21854872)) (.spT (.lf 15551582 18680386) (.lf 18262408 21819238))) (.lf 28933342 34648186)) (.spT (.spC (.spT (.lf 15551560 18654029) (.lf 18262382 21792876)) (.spT (.lf 15592443 18606749) (.lf 18226783 21739478))) (.lf 28905100 34365682))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15528826 18573423) (.lf 18235685 21707681)) (.spT (.lf 15513690 18532043) (.lf 18217912 21663247))) (.lf 28862845 34253220)) (.spT (.spC (.spT (.lf 15506101 18504265) (.lf 18208999 21633937)) (.spT (.lf 15490987 18471820) (.lf 18191251 21598442))) (.lf 28820607 34244028))) (.spC (.spT (.spC (.spT (.lf 15483420 18438428) (.lf 18182364 21563522)) (.spT (.lf 15475871 18395626) (.lf 18173499 21519196))) (.lf 28700787 34043016)) (.spT (.spC (.spT (.lf 15468299 18367863) (.lf 18164608 21489905)) (.spT (.lf 15453223 18335498) (.lf 18146904 21454497))) (.lf 28750347 33942285)))) (.spC (.spC (.spT (.spC (.spT (.lf 15453234 18297649) (.lf 18146917 21416650)) (.spT (.lf 15438180 18265330) (.lf 18129238 21381293))) (.lf 28708355 33842003)) (.spT (.spC (.spT (.lf 15423122 18235631) (.lf 18111556 21348555)) (.spT (.lf 15423122 18200291) (.lf 18111556 21313215))) (.lf 28694344 33759008))) (.spC (.spT (.spC (.spT (.lf 15408056 18165270) (.lf 18093864 21275153)) (.spT (.lf 15400544 18131499) (.lf 18085042 21239865))) (.lf 28652339 33658618)) (.spT (.spC (.spT (.lf 15392998 18103769) (.lf 18076182 21210613)) (.spT (.lf 15385497 18070047) (.lf 18067373 21175376))) (.lf 28610388 33558328)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩) (by decide +kernel) c4_B12_sub_90_p0 c4_B12_sub_90_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩) (by decide +kernel) c4_B12_sub_90_p2 c4_B12_sub_90_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩) (by decide +kernel) c4_B12_sub_90_p4 c4_B12_sub_90_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩) (by decide +kernel) c4_B12_sub_90_p6 c4_B12_sub_90_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩) (by decide +kernel) c4_B12_sub_90_p8 c4_B12_sub_90_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩) (by decide +kernel) c4_B12_sub_90_p10 c4_B12_sub_90_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩) (by decide +kernel) c4_B12_sub_90_p12 c4_B12_sub_90_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩) (by decide +kernel) c4_B12_sub_90_p14 c4_B12_sub_90_p15))))

private theorem c4_B12_sub_91_p0 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15378371 18031306) (.lf 18059005 21135197)) (.spT (.lf 15363382 17999129) (.lf 18041403 21099995))) (.lf 28583201 33462378)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_91_p1 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15363360 17978299) (.lf 18041377 21079160)) (.spT (.lf 15348386 17946152) (.lf 18023793 21043992))) (.lf 28555301 33285784)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_91_p2 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15348350 17911175) (.lf 18023750 21009007)) (.spT (.lf 15340874 17886346) (.lf 18014971 20982669))) (.lf 28513506 33185970)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_91_p3 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15333383 17855264) (.lf 18006175 20950075)) (.spT (.lf 15318438 17823181) (.lf 17988625 20914975))) (.lf 28499584 33103543)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_91_p4 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15318416 17793577) (.lf 17988599 20885367)) (.spT (.lf 15303486 17761525) (.lf 17971066 20850302))) (.lf 28471765 33018206)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_91_p5 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15303464 17796413) (.lf 17971041 20814987)) (.spT (.lf 15358680 17764324) (.lf 17953525 20779955))) (.lf 28353389 32932975)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_91_p6 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15288527 17740959) (.lf 17953499 20756586)) (.spT (.lf 15343688 17717650) (.lf 17936001 20730338))) (.lf 28325713 32836498)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_91_p7 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15336200 17689210) (.lf 17927247 20700427)) (.spT (.lf 15266172 17654230) (.lf 17927247 20665447))) (.lf 28311889 32675245)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_91_p8 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15258695 17626660) (.lf 17918468 20636403)) (.spT (.lf 15328689 17591731) (.lf 17918468 20601474))) (.lf 28360764 32666547)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_91_p9 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15243816 17572034) (.lf 17900995 20578842)) (.spT (.lf 15376167 17608480) (.lf 17892267 20543930))) (.lf 28346922 32505609)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_91_p10 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15369908 17581755) (.lf 17884983 20516010)) (.spT (.lf 15230181 17494409) (.lf 17884983 20498528))) (.lf 28274172 32420925)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_91_p11 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15354898 17528984) (.lf 17867518 20460374)) (.spT (.lf 15285103 17432991) (.lf 17867518 20434175))) (.lf 28246561 32336197)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_91_p12 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15277661 17465942) (.lf 17858819 20395905)) (.spT (.lf 15277661 17448485) (.lf 17858819 20378448))) (.lf 28232809 32265946)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_91_p13 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15268964 17420354) (.lf 17848653 20348648)) (.spT (.lf 15261520 17395674) (.lf 17839950 20322541))) (.lf 28219030 32150529)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_91_p14 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15261505 17367765) (.lf 17839933 20294629)) (.spT (.lf 15191818 17341683) (.lf 17839933 20268547))) (.lf 28236462 32066115)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_91_p15 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15176982 17308923) (.lf 17822511 20232928)) (.spT (.lf 15176982 17282866) (.lf 17822511 20206872))) (.lf 28208887 31992919)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_91 :
    evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15378371 18031306) (.lf 18059005 21135197)) (.spT (.lf 15363382 17999129) (.lf 18041403 21099995))) (.lf 28583201 33462378)) (.spT (.spC (.spT (.lf 15363360 17978299) (.lf 18041377 21079160)) (.spT (.lf 15348386 17946152) (.lf 18023793 21043992))) (.lf 28555301 33285784))) (.spC (.spT (.spC (.spT (.lf 15348350 17911175) (.lf 18023750 21009007)) (.spT (.lf 15340874 17886346) (.lf 18014971 20982669))) (.lf 28513506 33185970)) (.spT (.spC (.spT (.lf 15333383 17855264) (.lf 18006175 20950075)) (.spT (.lf 15318438 17823181) (.lf 17988625 20914975))) (.lf 28499584 33103543)))) (.spC (.spC (.spT (.spC (.spT (.lf 15318416 17793577) (.lf 17988599 20885367)) (.spT (.lf 15303486 17761525) (.lf 17971066 20850302))) (.lf 28471765 33018206)) (.spT (.spC (.spT (.lf 15303464 17796413) (.lf 17971041 20814987)) (.spT (.lf 15358680 17764324) (.lf 17953525 20779955))) (.lf 28353389 32932975))) (.spC (.spT (.spC (.spT (.lf 15288527 17740959) (.lf 17953499 20756586)) (.spT (.lf 15343688 17717650) (.lf 17936001 20730338))) (.lf 28325713 32836498)) (.spT (.spC (.spT (.lf 15336200 17689210) (.lf 17927247 20700427)) (.spT (.lf 15266172 17654230) (.lf 17927247 20665447))) (.lf 28311889 32675245))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15258695 17626660) (.lf 17918468 20636403)) (.spT (.lf 15328689 17591731) (.lf 17918468 20601474))) (.lf 28360764 32666547)) (.spT (.spC (.spT (.lf 15243816 17572034) (.lf 17900995 20578842)) (.spT (.lf 15376167 17608480) (.lf 17892267 20543930))) (.lf 28346922 32505609))) (.spC (.spT (.spC (.spT (.lf 15369908 17581755) (.lf 17884983 20516010)) (.spT (.lf 15230181 17494409) (.lf 17884983 20498528))) (.lf 28274172 32420925)) (.spT (.spC (.spT (.lf 15354898 17528984) (.lf 17867518 20460374)) (.spT (.lf 15285103 17432991) (.lf 17867518 20434175))) (.lf 28246561 32336197)))) (.spC (.spC (.spT (.spC (.spT (.lf 15277661 17465942) (.lf 17858819 20395905)) (.spT (.lf 15277661 17448485) (.lf 17858819 20378448))) (.lf 28232809 32265946)) (.spT (.spC (.spT (.lf 15268964 17420354) (.lf 17848653 20348648)) (.spT (.lf 15261520 17395674) (.lf 17839950 20322541))) (.lf 28219030 32150529))) (.spC (.spT (.spC (.spT (.lf 15261505 17367765) (.lf 17839933 20294629)) (.spT (.lf 15191818 17341683) (.lf 17839933 20268547))) (.lf 28236462 32066115)) (.spT (.spC (.spT (.lf 15176982 17308923) (.lf 17822511 20232928)) (.spT (.lf 15176982 17282866) (.lf 17822511 20206872))) (.lf 28208887 31992919)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩) (by decide +kernel) c4_B12_sub_91_p0 c4_B12_sub_91_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩) (by decide +kernel) c4_B12_sub_91_p2 c4_B12_sub_91_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩) (by decide +kernel) c4_B12_sub_91_p4 c4_B12_sub_91_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩) (by decide +kernel) c4_B12_sub_91_p6 c4_B12_sub_91_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩) (by decide +kernel) c4_B12_sub_91_p8 c4_B12_sub_91_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩) (by decide +kernel) c4_B12_sub_91_p10 c4_B12_sub_91_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩) (by decide +kernel) c4_B12_sub_91_p12 c4_B12_sub_91_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩) (by decide +kernel) c4_B12_sub_91_p14 c4_B12_sub_91_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 108856458 141739161) (.lf 127831437 166706239)) (.spT (.lf 110193104 141746519) (.lf 129401076 167020167))) (.spC (.spT (.lf 111438034 142289074) (.lf 130863012 167337073)) (.spT (.lf 112234436 142379460) (.lf 132405602 167722720)))) (.spC (.spC (.spT (.lf 113554296 142593718) (.lf 133962672 168235011)) (.spT (.lf 114892854 143215706) (.lf 135541800 168629793))) (.spC (.spT (.lf 116474585 143532260) (.lf 137407805 169296224)) (.spT (.lf 117847566 143768472) (.lf 139027543 169836136))))) = true) ∧
    (evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 205311772 266677173) (.lf 243332471 317054599)) (.spT (.lf 210586581 268768875) (.lf 249584096 318978176))) (.spC (.spT (.lf 215993117 270178037) (.lf 255991843 321176411)) (.spT (.lf 221553336 272678947) (.lf 262581732 323964441)))) = true) ∧
    (evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 398838890 517511822) (.lf 398838890 517511822)) (.lf 548403473 715084791)) (.spT (.spC (.lf 419313272 525298168) (.lf 419313272 525298168)) (.lf 577287109 726178480))) = true) ∧
    (evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 692594373 910667795) (.lf 764242067 1007690714)) (.lf 784152181 1013816903)) (.lf 1070948580 1395001990)) = true) ∧
    (evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1338823513 1762024971) (.lf 1590568105 2111034519)) (.spT (.lf 1946239636 2608201350) (.lf 2052674617 2760251322))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true) ∧
    (evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15783942 19105862) (.lf 18450635 22349138)) (.spT (.lf 15696563 18992083) (.lf 18432661 22304202))) (.lf 29188837 35318333)) (.spT (.spC (.spT (.lf 15688876 18955230) (.lf 18423634 22265727)) (.spT (.lf 15673592 18913585) (.lf 18405686 22220857))) (.lf 29146121 35215943))) (.spC (.spT (.spC (.spT (.lf 15658253 18881970) (.lf 18387673 22186005)) (.spT (.lf 15650622 18838776) (.lf 18378712 22141201))) (.lf 29103406 35090359)) (.spT (.spC (.spT (.lf 15635353 18800466) (.lf 18360781 22099669)) (.spT (.lf 15627730 18766266) (.lf 18351829 22063861))) (.lf 29075012 34898838)))) (.spC (.spC (.spT (.spC (.spT (.lf 15612364 18860014) (.lf 18333785 22011133)) (.spT (.lf 15668694 18755800) (.lf 18315916 21975394))) (.lf 29018114 34874600)) (.spT (.spC (.spT (.lf 15597117 18798007) (.lf 18315881 21946049)) (.spT (.lf 15581915 18765372) (.lf 18298029 21910346))) (.lf 28989776 34764317))) (.spC (.spT (.spC (.spT (.lf 15566754 18712958) (.lf 18280225 21854872)) (.spT (.lf 15551582 18680386) (.lf 18262408 21819238))) (.lf 28933342 34648186)) (.spT (.spC (.spT (.lf 15551560 18654029) (.lf 18262382 21792876)) (.spT (.lf 15592443 18606749) (.lf 18226783 21739478))) (.lf 28905100 34365682))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15528826 18573423) (.lf 18235685 21707681)) (.spT (.lf 15513690 18532043) (.lf 18217912 21663247))) (.lf 28862845 34253220)) (.spT (.spC (.spT (.lf 15506101 18504265) (.lf 18208999 21633937)) (.spT (.lf 15490987 18471820) (.lf 18191251 21598442))) (.lf 28820607 34244028))) (.spC (.spT (.spC (.spT (.lf 15483420 18438428) (.lf 18182364 21563522)) (.spT (.lf 15475871 18395626) (.lf 18173499 21519196))) (.lf 28700787 34043016)) (.spT (.spC (.spT (.lf 15468299 18367863) (.lf 18164608 21489905)) (.spT (.lf 15453223 18335498) (.lf 18146904 21454497))) (.lf 28750347 33942285)))) (.spC (.spC (.spT (.spC (.spT (.lf 15453234 18297649) (.lf 18146917 21416650)) (.spT (.lf 15438180 18265330) (.lf 18129238 21381293))) (.lf 28708355 33842003)) (.spT (.spC (.spT (.lf 15423122 18235631) (.lf 18111556 21348555)) (.spT (.lf 15423122 18200291) (.lf 18111556 21313215))) (.lf 28694344 33759008))) (.spC (.spT (.spC (.spT (.lf 15408056 18165270) (.lf 18093864 21275153)) (.spT (.lf 15400544 18131499) (.lf 18085042 21239865))) (.lf 28652339 33658618)) (.spT (.spC (.spT (.lf 15392998 18103769) (.lf 18076182 21210613)) (.spT (.lf 15385497 18070047) (.lf 18067373 21175376))) (.lf 28610388 33558328)))))) = true) ∧
    (evalC4Tree fn4_B12_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15378371 18031306) (.lf 18059005 21135197)) (.spT (.lf 15363382 17999129) (.lf 18041403 21099995))) (.lf 28583201 33462378)) (.spT (.spC (.spT (.lf 15363360 17978299) (.lf 18041377 21079160)) (.spT (.lf 15348386 17946152) (.lf 18023793 21043992))) (.lf 28555301 33285784))) (.spC (.spT (.spC (.spT (.lf 15348350 17911175) (.lf 18023750 21009007)) (.spT (.lf 15340874 17886346) (.lf 18014971 20982669))) (.lf 28513506 33185970)) (.spT (.spC (.spT (.lf 15333383 17855264) (.lf 18006175 20950075)) (.spT (.lf 15318438 17823181) (.lf 17988625 20914975))) (.lf 28499584 33103543)))) (.spC (.spC (.spT (.spC (.spT (.lf 15318416 17793577) (.lf 17988599 20885367)) (.spT (.lf 15303486 17761525) (.lf 17971066 20850302))) (.lf 28471765 33018206)) (.spT (.spC (.spT (.lf 15303464 17796413) (.lf 17971041 20814987)) (.spT (.lf 15358680 17764324) (.lf 17953525 20779955))) (.lf 28353389 32932975))) (.spC (.spT (.spC (.spT (.lf 15288527 17740959) (.lf 17953499 20756586)) (.spT (.lf 15343688 17717650) (.lf 17936001 20730338))) (.lf 28325713 32836498)) (.spT (.spC (.spT (.lf 15336200 17689210) (.lf 17927247 20700427)) (.spT (.lf 15266172 17654230) (.lf 17927247 20665447))) (.lf 28311889 32675245))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15258695 17626660) (.lf 17918468 20636403)) (.spT (.lf 15328689 17591731) (.lf 17918468 20601474))) (.lf 28360764 32666547)) (.spT (.spC (.spT (.lf 15243816 17572034) (.lf 17900995 20578842)) (.spT (.lf 15376167 17608480) (.lf 17892267 20543930))) (.lf 28346922 32505609))) (.spC (.spT (.spC (.spT (.lf 15369908 17581755) (.lf 17884983 20516010)) (.spT (.lf 15230181 17494409) (.lf 17884983 20498528))) (.lf 28274172 32420925)) (.spT (.spC (.spT (.lf 15354898 17528984) (.lf 17867518 20460374)) (.spT (.lf 15285103 17432991) (.lf 17867518 20434175))) (.lf 28246561 32336197)))) (.spC (.spC (.spT (.spC (.spT (.lf 15277661 17465942) (.lf 17858819 20395905)) (.spT (.lf 15277661 17448485) (.lf 17858819 20378448))) (.lf 28232809 32265946)) (.spT (.spC (.spT (.lf 15268964 17420354) (.lf 17848653 20348648)) (.spT (.lf 15261520 17395674) (.lf 17839950 20322541))) (.lf 28219030 32150529))) (.spC (.spT (.spC (.spT (.lf 15261505 17367765) (.lf 17839933 20294629)) (.spT (.lf 15191818 17341683) (.lf 17839933 20268547))) (.lf 28236462 32066115)) (.spT (.spC (.spT (.lf 15176982 17308923) (.lf 17822511 20232928)) (.spT (.lf 15176982 17282866) (.lf 17822511 20206872))) (.lf 28208887 31992919)))))) = true) :=
  ⟨c4_B12_sub_84, c4_B12_sub_85, c4_B12_sub_86, c4_B12_sub_87, c4_B12_sub_88, c4_B12_bot_s2_0, c4_B12_sub_90, c4_B12_sub_91⟩
