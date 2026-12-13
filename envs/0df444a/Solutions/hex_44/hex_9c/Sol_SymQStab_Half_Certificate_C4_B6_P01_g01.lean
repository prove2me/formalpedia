-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:20:31.090082+00:00
-- url     : https://prove2.me/submissions/71f8a949-2bb1-4118-9f40-5204eb68b836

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
import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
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

private theorem c4_B6_sub_32_p0 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 167374721 270499324) (.lf 198370039 321641599)) (.spT (.lf 169347704 270870780) (.lf 200708390 322615912))) (.spC (.spT (.lf 171514729 271392857) (.lf 203276716 323800136)) (.spT (.lf 173707150 272726424) (.lf 205875140 324999408)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_32_p1 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 175349209 273723889) (.lf 208303468 326613441)) (.spT (.lf 177416193 274739797) (.lf 210758912 327841163))) (.spC (.spT (.lf 179507688 276181816) (.lf 213243471 329492683)) (.spT (.lf 181202291 277229180) (.lf 215757147 331168467)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_32 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 167374721 270499324) (.lf 198370039 321641599)) (.spT (.lf 169347704 270870780) (.lf 200708390 322615912))) (.spC (.spT (.lf 171514729 271392857) (.lf 203276716 323800136)) (.spT (.lf 173707150 272726424) (.lf 205875140 324999408)))) (.spC (.spC (.spT (.lf 175349209 273723889) (.lf 208303468 326613441)) (.spT (.lf 177416193 274739797) (.lf 210758912 327841163))) (.spC (.spT (.lf 179507688 276181816) (.lf 213243471 329492683)) (.spT (.lf 181202291 277229180) (.lf 215757147 331168467))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B6_sub_32_p0 c4_B6_sub_32_p1)

theorem c4_B6_sub_33 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 322427053 531050023) (.lf 382135767 635540271)) (.spT (.lf 332023097 535143150) (.lf 393508855 642743227))) (.spC (.spT (.lf 339651413 541133611) (.lf 404422148 650138019)) (.spT (.lf 348394915 547956358) (.lf 414833015 658146378)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_34 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 625237971 1070799777) (.lf 625237971 1070799777)) (.lf 741022780 1290790915)) (.spT (.lf 661720669 1098464658) (.lf 784261534 1322101737))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_35 :
    evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1202297801 2208478148) (.lf 1202297801 2208478148)) (.lf 1411872647 2660718605)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_bot_s0_4 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B6_sub_37_p0 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 17135799 25469321) (.lf 17135799 25469321)) (.lf 21503748 32021245)) (.spT (.spC (.lf 16868574 25089115) (.lf 16868574 25089115)) (.lf 21377995 31769739))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_37_p1 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 16770501 24920561) (.lf 16770501 24920561)) (.lf 21253704 31562344)) (.spT (.spC (.lf 16688773 24725063) (.lf 16688773 24725063)) (.lf 21150129 31334478))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_37_p2 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 16606784 24467672) (.lf 16606784 24467672)) (.lf 21046222 31126828)) (.spT (.spC (.lf 16346394 24240550) (.spT (.lf 14152878 20878535) (.lf 16394284 24208623))) (.lf 20923384 30942571))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_37_p3 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14097485 20777196) (.lf 16330118 24094251)) (.spT (.lf 14017655 20661309) (.lf 16274465 23998846))) (.lf 20841492 30738240)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_37_p4 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13938202 20540836) (.lf 16218998 23898675)) (.spT (.lf 13883862 20459079) (.lf 16155766 23803827))) (.lf 20719849 30535502)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_37_p5 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13843268 20368612) (.lf 16108530 23703581)) (.spT (.lf 13789455 20271994) (.lf 16045912 23593999))) (.lf 20621838 30358258)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_37_p6 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13749030 20131351) (.lf 15998872 23506113)) (.spT (.lf 13702174 20049382) (.lf 15944348 23412643))) (.lf 20521342 30177365)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_37_p7 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13666502 19977322) (.lf 15902839 23331828)) (.spT (.lf 13613429 19882272) (.lf 15841081 23223750))) (.lf 20441472 29977427)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_37_p8 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13563891 19798530) (.lf 15783437 23127849)) (.spT (.lf 13400935 19607808) (.lf 15736878 23050251))) (.lf 20341855 29818039)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_37_p9 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13355637 19522367) (.lf 15683684 22953173)) (.spT (.lf 13316162 19439796) (.lf 15637328 22860462))) (.lf 20253121 29660536)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_37_p10 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13261364 19375085) (.lf 15572978 22781674)) (.spT (.lf 13235412 19305563) (.lf 15542502 22705485))) (.lf 20174162 29492747)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_37_p11 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13191384 19251145) (.lf 15490799 22609502)) (.spT (.lf 13122832 19155625) (.lf 15445724 22534377))) (.lf 20095509 29345312)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_37_p12 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13071671 19053510) (.lf 15385507 22449140)) (.spT (.lf 13009905 18949476) (.lf 15348091 22366824))) (.lf 20017164 29188622)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_37 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 17135799 25469321) (.lf 17135799 25469321)) (.lf 21503748 32021245)) (.spT (.spC (.lf 16868574 25089115) (.lf 16868574 25089115)) (.lf 21377995 31769739))) (.spC (.spT (.spC (.lf 16770501 24920561) (.lf 16770501 24920561)) (.lf 21253704 31562344)) (.spT (.spC (.lf 16688773 24725063) (.lf 16688773 24725063)) (.lf 21150129 31334478)))) (.spC (.spC (.spT (.spC (.lf 16606784 24467672) (.lf 16606784 24467672)) (.lf 21046222 31126828)) (.spT (.spC (.lf 16346394 24240550) (.spT (.lf 14152878 20878535) (.lf 16394284 24208623))) (.lf 20923384 30942571))) (.spC (.spT (.spC (.spT (.lf 14097485 20777196) (.lf 16330118 24094251)) (.spT (.lf 14017655 20661309) (.lf 16274465 23998846))) (.lf 20841492 30738240)) (.spT (.spC (.spT (.lf 13938202 20540836) (.lf 16218998 23898675)) (.spT (.lf 13883862 20459079) (.lf 16155766 23803827))) (.lf 20719849 30535502))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13843268 20368612) (.lf 16108530 23703581)) (.spT (.lf 13789455 20271994) (.lf 16045912 23593999))) (.lf 20621838 30358258)) (.spT (.spC (.spT (.lf 13749030 20131351) (.lf 15998872 23506113)) (.spT (.lf 13702174 20049382) (.lf 15944348 23412643))) (.lf 20521342 30177365))) (.spC (.spT (.spC (.spT (.lf 13666502 19977322) (.lf 15902839 23331828)) (.spT (.lf 13613429 19882272) (.lf 15841081 23223750))) (.lf 20441472 29977427)) (.spT (.spC (.spT (.lf 13563891 19798530) (.lf 15783437 23127849)) (.spT (.lf 13400935 19607808) (.lf 15736878 23050251))) (.lf 20341855 29818039)))) (.spC (.spC (.spT (.spC (.spT (.lf 13355637 19522367) (.lf 15683684 22953173)) (.spT (.lf 13316162 19439796) (.lf 15637328 22860462))) (.lf 20253121 29660536)) (.spT (.spC (.spT (.lf 13261364 19375085) (.lf 15572978 22781674)) (.spT (.lf 13235412 19305563) (.lf 15542502 22705485))) (.lf 20174162 29492747))) (.spC (.spT (.spC (.spT (.lf 13191384 19251145) (.lf 15490799 22609502)) (.spT (.lf 13122832 19155625) (.lf 15445724 22534377))) (.lf 20095509 29345312)) (.spT (.spC (.spT (.lf 13071671 19053510) (.lf 15385507 22449140)) (.spT (.lf 13009905 18949476) (.lf 15348091 22366824))) (.lf 20017164 29188622)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩) (by decide +kernel) c4_B6_sub_37_p0 c4_B6_sub_37_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩) (by decide +kernel) c4_B6_sub_37_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩) (by decide +kernel) c4_B6_sub_37_p3 c4_B6_sub_37_p4))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩) (by decide +kernel) c4_B6_sub_37_p5 c4_B6_sub_37_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩) (by decide +kernel) c4_B6_sub_37_p7 c4_B6_sub_37_p8)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩) (by decide +kernel) c4_B6_sub_37_p9 c4_B6_sub_37_p10) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩) (by decide +kernel) c4_B6_sub_37_p11 c4_B6_sub_37_p12))))

private theorem c4_B6_sub_38_p0 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12975481 18886719) (.lf 15307480 22295026)) (.spT (.lf 12937578 18814698) (.lf 15262765 22213048))) (.lf 19935040 29043360)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_38_p1 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12899725 18742663) (.lf 15218108 22131070)) (.spT (.lf 12861969 18678346) (.lf 15173567 22056835))) (.lf 19857321 28897636)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_38_p2 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12794873 18584601) (.lf 15129272 21982778)) (.spT (.lf 12734128 18489483) (.lf 15092299 21908832))) (.lf 19779998 28752574)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_38_p3 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12700158 18438774) (.lf 15052039 21849001)) (.spT (.lf 12663023 18360722) (.lf 15008027 21760978))) (.lf 19722106 28617491)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_38_p4 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12628881 18298628) (.lf 14967563 21689717)) (.spT (.lf 12592063 18235786) (.lf 14923926 21616988))) (.lf 19655039 28483326)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_38_p5 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12567421 18115447) (.lf 14894721 21548215)) (.spT (.lf 12524633 18054690) (.lf 14844009 21475770))) (.lf 19578411 28358805)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_38_p6 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12430152 17935069) (.lf 14800553 21403949)) (.spT (.lf 12405898 17941781) (.lf 14771673 21346191))) (.lf 19511572 28234607)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_38_p7 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12369623 17824416) (.lf 14728481 21276404)) (.spT (.lf 12339394 17760866) (.lf 14692488 21204418))) (.lf 19454520 28101487)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_38_p8 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12252251 17705365) (.lf 14656898 21140575)) (.spT (.lf 12216250 17658036) (.lf 14613832 21083153))) (.lf 19397891 27988857)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_38_p9 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12189165 17596954) (.lf 14581431 21014476)) (.spT (.lf 12165358 17489822) (.lf 14552951 20957518))) (.lf 19341172 27875419)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_38_p10 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12131773 17430117) (.lf 14512775 20888239)) (.spT (.lf 12102255 17374971) (.lf 14477464 20824679))) (.lf 19284454 27762092)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_38_p11 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12016340 17326098) (.lf 14442174 20767397)) (.spT (.lf 11987046 17221878) (.lf 14406967 20711065))) (.lf 19228066 27649317)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_38_p12 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11963986 17164992) (.lf 14379251 20647467)) (.spT (.lf 11940619 17115625) (.lf 14351166 20591298))) (.lf 19172335 27537524)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_38_p13 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11905705 17057314) (.lf 14309204 20522825)) (.spT (.lf 11882406 17008091) (.lf 14281202 20466820))) (.lf 19116275 27425406)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_38_p14 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11855183 16966147) (.lf 14248483 20416952)) (.spT (.lf 11826296 16912062) (.lf 14213764 20354458))) (.lf 19060216 27313396)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_38_p15 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11782520 16828567) (.lf 14194471 20294014)) (.spT (.lf 11720559 16769675) (.lf 14153128 20252671))) (.lf 19013773 27220510)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_38 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12975481 18886719) (.lf 15307480 22295026)) (.spT (.lf 12937578 18814698) (.lf 15262765 22213048))) (.lf 19935040 29043360)) (.spT (.spC (.spT (.lf 12899725 18742663) (.lf 15218108 22131070)) (.spT (.lf 12861969 18678346) (.lf 15173567 22056835))) (.lf 19857321 28897636))) (.spC (.spT (.spC (.spT (.lf 12794873 18584601) (.lf 15129272 21982778)) (.spT (.lf 12734128 18489483) (.lf 15092299 21908832))) (.lf 19779998 28752574)) (.spT (.spC (.spT (.lf 12700158 18438774) (.lf 15052039 21849001)) (.spT (.lf 12663023 18360722) (.lf 15008027 21760978))) (.lf 19722106 28617491)))) (.spC (.spC (.spT (.spC (.spT (.lf 12628881 18298628) (.lf 14967563 21689717)) (.spT (.lf 12592063 18235786) (.lf 14923926 21616988))) (.lf 19655039 28483326)) (.spT (.spC (.spT (.lf 12567421 18115447) (.lf 14894721 21548215)) (.spT (.lf 12524633 18054690) (.lf 14844009 21475770))) (.lf 19578411 28358805))) (.spC (.spT (.spC (.spT (.lf 12430152 17935069) (.lf 14800553 21403949)) (.spT (.lf 12405898 17941781) (.lf 14771673 21346191))) (.lf 19511572 28234607)) (.spT (.spC (.spT (.lf 12369623 17824416) (.lf 14728481 21276404)) (.spT (.lf 12339394 17760866) (.lf 14692488 21204418))) (.lf 19454520 28101487))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12252251 17705365) (.lf 14656898 21140575)) (.spT (.lf 12216250 17658036) (.lf 14613832 21083153))) (.lf 19397891 27988857)) (.spT (.spC (.spT (.lf 12189165 17596954) (.lf 14581431 21014476)) (.spT (.lf 12165358 17489822) (.lf 14552951 20957518))) (.lf 19341172 27875419))) (.spC (.spT (.spC (.spT (.lf 12131773 17430117) (.lf 14512775 20888239)) (.spT (.lf 12102255 17374971) (.lf 14477464 20824679))) (.lf 19284454 27762092)) (.spT (.spC (.spT (.lf 12016340 17326098) (.lf 14442174 20767397)) (.spT (.lf 11987046 17221878) (.lf 14406967 20711065))) (.lf 19228066 27649317)))) (.spC (.spC (.spT (.spC (.spT (.lf 11963986 17164992) (.lf 14379251 20647467)) (.spT (.lf 11940619 17115625) (.lf 14351166 20591298))) (.lf 19172335 27537524)) (.spT (.spC (.spT (.lf 11905705 17057314) (.lf 14309204 20522825)) (.spT (.lf 11882406 17008091) (.lf 14281202 20466820))) (.lf 19116275 27425406))) (.spC (.spT (.spC (.spT (.lf 11855183 16966147) (.lf 14248483 20416952)) (.spT (.lf 11826296 16912062) (.lf 14213764 20354458))) (.lf 19060216 27313396)) (.spT (.spC (.spT (.lf 11782520 16828567) (.lf 14194471 20294014)) (.spT (.lf 11720559 16769675) (.lf 14153128 20252671))) (.lf 19013773 27220510)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩) (by decide +kernel) c4_B6_sub_38_p0 c4_B6_sub_38_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩) (by decide +kernel) c4_B6_sub_38_p2 c4_B6_sub_38_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩) (by decide +kernel) c4_B6_sub_38_p4 c4_B6_sub_38_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩) (by decide +kernel) c4_B6_sub_38_p6 c4_B6_sub_38_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩) (by decide +kernel) c4_B6_sub_38_p8 c4_B6_sub_38_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩) (by decide +kernel) c4_B6_sub_38_p10 c4_B6_sub_38_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩) (by decide +kernel) c4_B6_sub_38_p12 c4_B6_sub_38_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩) (by decide +kernel) c4_B6_sub_38_p14 c4_B6_sub_38_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 167374721 270499324) (.lf 198370039 321641599)) (.spT (.lf 169347704 270870780) (.lf 200708390 322615912))) (.spC (.spT (.lf 171514729 271392857) (.lf 203276716 323800136)) (.spT (.lf 173707150 272726424) (.lf 205875140 324999408)))) (.spC (.spC (.spT (.lf 175349209 273723889) (.lf 208303468 326613441)) (.spT (.lf 177416193 274739797) (.lf 210758912 327841163))) (.spC (.spT (.lf 179507688 276181816) (.lf 213243471 329492683)) (.spT (.lf 181202291 277229180) (.lf 215757147 331168467))))) = true) ∧
    (evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 322427053 531050023) (.lf 382135767 635540271)) (.spT (.lf 332023097 535143150) (.lf 393508855 642743227))) (.spC (.spT (.lf 339651413 541133611) (.lf 404422148 650138019)) (.spT (.lf 348394915 547956358) (.lf 414833015 658146378)))) = true) ∧
    (evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 625237971 1070799777) (.lf 625237971 1070799777)) (.lf 741022780 1290790915)) (.spT (.lf 661720669 1098464658) (.lf 784261534 1322101737))) = true) ∧
    (evalC4Tree fn4_B6_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1202297801 2208478148) (.lf 1202297801 2208478148)) (.lf 1411872647 2660718605)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 17135799 25469321) (.lf 17135799 25469321)) (.lf 21503748 32021245)) (.spT (.spC (.lf 16868574 25089115) (.lf 16868574 25089115)) (.lf 21377995 31769739))) (.spC (.spT (.spC (.lf 16770501 24920561) (.lf 16770501 24920561)) (.lf 21253704 31562344)) (.spT (.spC (.lf 16688773 24725063) (.lf 16688773 24725063)) (.lf 21150129 31334478)))) (.spC (.spC (.spT (.spC (.lf 16606784 24467672) (.lf 16606784 24467672)) (.lf 21046222 31126828)) (.spT (.spC (.lf 16346394 24240550) (.spT (.lf 14152878 20878535) (.lf 16394284 24208623))) (.lf 20923384 30942571))) (.spC (.spT (.spC (.spT (.lf 14097485 20777196) (.lf 16330118 24094251)) (.spT (.lf 14017655 20661309) (.lf 16274465 23998846))) (.lf 20841492 30738240)) (.spT (.spC (.spT (.lf 13938202 20540836) (.lf 16218998 23898675)) (.spT (.lf 13883862 20459079) (.lf 16155766 23803827))) (.lf 20719849 30535502))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13843268 20368612) (.lf 16108530 23703581)) (.spT (.lf 13789455 20271994) (.lf 16045912 23593999))) (.lf 20621838 30358258)) (.spT (.spC (.spT (.lf 13749030 20131351) (.lf 15998872 23506113)) (.spT (.lf 13702174 20049382) (.lf 15944348 23412643))) (.lf 20521342 30177365))) (.spC (.spT (.spC (.spT (.lf 13666502 19977322) (.lf 15902839 23331828)) (.spT (.lf 13613429 19882272) (.lf 15841081 23223750))) (.lf 20441472 29977427)) (.spT (.spC (.spT (.lf 13563891 19798530) (.lf 15783437 23127849)) (.spT (.lf 13400935 19607808) (.lf 15736878 23050251))) (.lf 20341855 29818039)))) (.spC (.spC (.spT (.spC (.spT (.lf 13355637 19522367) (.lf 15683684 22953173)) (.spT (.lf 13316162 19439796) (.lf 15637328 22860462))) (.lf 20253121 29660536)) (.spT (.spC (.spT (.lf 13261364 19375085) (.lf 15572978 22781674)) (.spT (.lf 13235412 19305563) (.lf 15542502 22705485))) (.lf 20174162 29492747))) (.spC (.spT (.spC (.spT (.lf 13191384 19251145) (.lf 15490799 22609502)) (.spT (.lf 13122832 19155625) (.lf 15445724 22534377))) (.lf 20095509 29345312)) (.spT (.spC (.spT (.lf 13071671 19053510) (.lf 15385507 22449140)) (.spT (.lf 13009905 18949476) (.lf 15348091 22366824))) (.lf 20017164 29188622)))))) = true) ∧
    (evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12975481 18886719) (.lf 15307480 22295026)) (.spT (.lf 12937578 18814698) (.lf 15262765 22213048))) (.lf 19935040 29043360)) (.spT (.spC (.spT (.lf 12899725 18742663) (.lf 15218108 22131070)) (.spT (.lf 12861969 18678346) (.lf 15173567 22056835))) (.lf 19857321 28897636))) (.spC (.spT (.spC (.spT (.lf 12794873 18584601) (.lf 15129272 21982778)) (.spT (.lf 12734128 18489483) (.lf 15092299 21908832))) (.lf 19779998 28752574)) (.spT (.spC (.spT (.lf 12700158 18438774) (.lf 15052039 21849001)) (.spT (.lf 12663023 18360722) (.lf 15008027 21760978))) (.lf 19722106 28617491)))) (.spC (.spC (.spT (.spC (.spT (.lf 12628881 18298628) (.lf 14967563 21689717)) (.spT (.lf 12592063 18235786) (.lf 14923926 21616988))) (.lf 19655039 28483326)) (.spT (.spC (.spT (.lf 12567421 18115447) (.lf 14894721 21548215)) (.spT (.lf 12524633 18054690) (.lf 14844009 21475770))) (.lf 19578411 28358805))) (.spC (.spT (.spC (.spT (.lf 12430152 17935069) (.lf 14800553 21403949)) (.spT (.lf 12405898 17941781) (.lf 14771673 21346191))) (.lf 19511572 28234607)) (.spT (.spC (.spT (.lf 12369623 17824416) (.lf 14728481 21276404)) (.spT (.lf 12339394 17760866) (.lf 14692488 21204418))) (.lf 19454520 28101487))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12252251 17705365) (.lf 14656898 21140575)) (.spT (.lf 12216250 17658036) (.lf 14613832 21083153))) (.lf 19397891 27988857)) (.spT (.spC (.spT (.lf 12189165 17596954) (.lf 14581431 21014476)) (.spT (.lf 12165358 17489822) (.lf 14552951 20957518))) (.lf 19341172 27875419))) (.spC (.spT (.spC (.spT (.lf 12131773 17430117) (.lf 14512775 20888239)) (.spT (.lf 12102255 17374971) (.lf 14477464 20824679))) (.lf 19284454 27762092)) (.spT (.spC (.spT (.lf 12016340 17326098) (.lf 14442174 20767397)) (.spT (.lf 11987046 17221878) (.lf 14406967 20711065))) (.lf 19228066 27649317)))) (.spC (.spC (.spT (.spC (.spT (.lf 11963986 17164992) (.lf 14379251 20647467)) (.spT (.lf 11940619 17115625) (.lf 14351166 20591298))) (.lf 19172335 27537524)) (.spT (.spC (.spT (.lf 11905705 17057314) (.lf 14309204 20522825)) (.spT (.lf 11882406 17008091) (.lf 14281202 20466820))) (.lf 19116275 27425406))) (.spC (.spT (.spC (.spT (.lf 11855183 16966147) (.lf 14248483 20416952)) (.spT (.lf 11826296 16912062) (.lf 14213764 20354458))) (.lf 19060216 27313396)) (.spT (.spC (.spT (.lf 11782520 16828567) (.lf 14194471 20294014)) (.spT (.lf 11720559 16769675) (.lf 14153128 20252671))) (.lf 19013773 27220510)))))) = true) :=
  ⟨c4_B6_sub_32, c4_B6_sub_33, c4_B6_sub_34, c4_B6_sub_35, c4_B6_bot_s0_4, c4_B6_sub_37, c4_B6_sub_38⟩
