-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P05_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:08:47.672853+00:00
-- url     : https://prove2.me/submissions/7ed5f2fb-432d-430d-8724-219dd48453b6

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

theorem c4_B2a_sub_108 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1256576805 1624848079) (.lf 1374716505 1807427615)) (.spT (.lf 1282574946 1604881253) (.lf 1518261795 1961152072))) (.spC (.lf 1821890298 2503540220) (.spT (.lf 1738588079 2316169300) (.lf 1846798955 2489306702)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_bot_s1_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B2a_sub_110_p0 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 17150982 17150982) (.lf 18870603 20391372)) (.spT (.lf 17128572 17128572) (.lf 18852229 20372997))) (.lf 28875241 31196301)) (.spT (.spT (.lf 17095197 17095197) (.lf 18787932 20352731)) (.lf 28832964 31141841))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_110_p1 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17051140 17051140) (.lf 18778776 20284447)) (.spT (.lf 17007584 17007584) (.lf 22256390 22256390))) (.spC (.lf 28776760 31061681) (.spT (.lf 27505195 27505195) (.lf 28748658 31075732)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_110_p2 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16964521 16964521) (.lf 22217180 22217180)) (.spT (.lf 16921945 16921945) (.lf 22178501 22178501))) (.spC (.lf 28692508 30964761) (.spT (.lf 27435056 27435056) (.lf 28692508 30992781)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_110_p3 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16879847 16879847) (.lf 22140343 22140343)) (.spT (.lf 16838223 16838223) (.lf 22102701 22102701))) (.spC (.lf 28636522 30873378) (.spT (.lf 27367180 27367180) (.lf 28636522 30915326)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_110_p4 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16797064 16797064) (.lf 22065567 22065567)) (.spT (.lf 16756365 16756365) (.lf 22028935 22028935))) (.spC (.lf 28553087 30777431) (.spT (.lf 27301505 27301505) (.lf 28580971 30833199)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_110_p5 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16716120 16716120) (.lf 21992798 21992798)) (.spT (.lf 16676321 16676321) (.lf 21957148 21957148))) (.spC (.lf 28483445 30683887) (.spT (.lf 27237975 27237975) (.lf 28539077 30767335)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_110_p6 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16636964 16636964) (.lf 21921981 21921981)) (.spT (.lf 16598042 16598042) (.lf 21887288 21887288))) (.spC (.spT (.lf 27206997 27206997) (.lf 28519516 30735374)) (.spT (.lf 27176534 27176534) (.lf 28491679 30707536)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_110_p7 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16559549 16559549) (.lf 21853065 21853065)) (.spT (.lf 16521480 16521480) (.lf 21819304 21819304))) (.spC (.spT (.lf 27146580 27146580) (.lf 28477726 30677855)) (.spT (.lf 27117129 27117129) (.lf 28463841 30636200)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_110 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17150982 17150982) (.lf 18870603 20391372)) (.spT (.lf 17128572 17128572) (.lf 18852229 20372997))) (.lf 28875241 31196301)) (.spT (.spT (.lf 17095197 17095197) (.lf 18787932 20352731)) (.lf 28832964 31141841))) (.spT (.spC (.spT (.lf 17051140 17051140) (.lf 18778776 20284447)) (.spT (.lf 17007584 17007584) (.lf 22256390 22256390))) (.spC (.lf 28776760 31061681) (.spT (.lf 27505195 27505195) (.lf 28748658 31075732))))) (.spC (.spT (.spC (.spT (.lf 16964521 16964521) (.lf 22217180 22217180)) (.spT (.lf 16921945 16921945) (.lf 22178501 22178501))) (.spC (.lf 28692508 30964761) (.spT (.lf 27435056 27435056) (.lf 28692508 30992781)))) (.spT (.spC (.spT (.lf 16879847 16879847) (.lf 22140343 22140343)) (.spT (.lf 16838223 16838223) (.lf 22102701 22102701))) (.spC (.lf 28636522 30873378) (.spT (.lf 27367180 27367180) (.lf 28636522 30915326)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16797064 16797064) (.lf 22065567 22065567)) (.spT (.lf 16756365 16756365) (.lf 22028935 22028935))) (.spC (.lf 28553087 30777431) (.spT (.lf 27301505 27301505) (.lf 28580971 30833199)))) (.spT (.spC (.spT (.lf 16716120 16716120) (.lf 21992798 21992798)) (.spT (.lf 16676321 16676321) (.lf 21957148 21957148))) (.spC (.lf 28483445 30683887) (.spT (.lf 27237975 27237975) (.lf 28539077 30767335))))) (.spC (.spT (.spC (.spT (.lf 16636964 16636964) (.lf 21921981 21921981)) (.spT (.lf 16598042 16598042) (.lf 21887288 21887288))) (.spC (.spT (.lf 27206997 27206997) (.lf 28519516 30735374)) (.spT (.lf 27176534 27176534) (.lf 28491679 30707536)))) (.spT (.spC (.spT (.lf 16559549 16559549) (.lf 21853065 21853065)) (.spT (.lf 16521480 16521480) (.lf 21819304 21819304))) (.spC (.spT (.lf 27146580 27146580) (.lf 28477726 30677855)) (.spT (.lf 27117129 27117129) (.lf 28463841 30636200))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) c4_B2a_sub_110_p0 c4_B2a_sub_110_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) c4_B2a_sub_110_p2 c4_B2a_sub_110_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) c4_B2a_sub_110_p4 c4_B2a_sub_110_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) c4_B2a_sub_110_p6 c4_B2a_sub_110_p7)))

private theorem c4_B2a_sub_111_p0 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15803311 16971899) (.lf 21786001 21786001)) (.spT (.lf 15772475 16932552) (.lf 21753149 21753149))) (.spC (.spT (.lf 27088173 27088173) (.lf 28426772 30612944)) (.spT (.lf 27059707 27059707) (.lf 28412899 30571323)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_111_p1 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15678129 16834347) (.lf 21720742 21720742)) (.spT (.lf 15655152 16865018) (.lf 21688775 21688775))) (.spC (.spT (.lf 27031725 27031725) (.lf 28385152 30547741)) (.spT (.lf 27004221 27004221) (.lf 28371305 30520048)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_111_p2 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15623767 16761165) (.lf 21657242 21657242)) (.spT (.lf 15600891 16729729) (.lf 21626137 21626137))) (.spC (.spT (.lf 26977188 26977188) (.lf 28347556 30480232)) (.spT (.lf 26950621 26950621) (.lf 28333714 30452549)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_111_p3 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15578061 16700518) (.lf 21595457 21595457)) (.spT (.lf 15555230 16669143) (.lf 21565194 21565194))) (.spC (.spT (.lf 26924515 26924515) (.lf 28319873 30421644)) (.spT (.lf 26898863 26898863) (.lf 28292243 30394015)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_111_p4 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15522827 16633993) (.lf 21535344 21535344)) (.spT (.lf 15507713 16601497) (.lf 21505902 21505902))) (.spC (.spT (.lf 26873661 26873661) (.lf 28278401 30374409)) (.spT (.lf 26848903 26848903) (.lf 28264613 30346834)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_111_p5 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15477454 16572391) (.lf 21476863 21476863)) (.spT (.lf 15462368 16539958) (.lf 21448222 21448222))) (.spC (.spT (.lf 26824583 26824583) (.lf 28244659 30318429)) (.spT (.lf 26800697 26800697) (.lf 28230854 30290820)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_111_p6 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15432198 16512172) (.lf 21419975 21419975)) (.spT (.lf 15339570 16481136) (.lf 21392116 21392116))) (.spC (.spT (.lf 26777240 26777240) (.lf 28217103 30256275)) (.spT (.lf 26754206 26754206) (.lf 28203325 30242497)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_111_p7 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15317119 16450867) (.lf 21364641 21364641)) (.spT (.lf 15302160 16418561) (.lf 21337546 21337546))) (.spC (.spT (.lf 26731590 26731590) (.lf 28175796 30214211)) (.spT (.lf 26709389 26709389) (.lf 28162045 30186709)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_111 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15803311 16971899) (.lf 21786001 21786001)) (.spT (.lf 15772475 16932552) (.lf 21753149 21753149))) (.spC (.spT (.lf 27088173 27088173) (.lf 28426772 30612944)) (.spT (.lf 27059707 27059707) (.lf 28412899 30571323)))) (.spT (.spC (.spT (.lf 15678129 16834347) (.lf 21720742 21720742)) (.spT (.lf 15655152 16865018) (.lf 21688775 21688775))) (.spC (.spT (.lf 27031725 27031725) (.lf 28385152 30547741)) (.spT (.lf 27004221 27004221) (.lf 28371305 30520048))))) (.spC (.spT (.spC (.spT (.lf 15623767 16761165) (.lf 21657242 21657242)) (.spT (.lf 15600891 16729729) (.lf 21626137 21626137))) (.spC (.spT (.lf 26977188 26977188) (.lf 28347556 30480232)) (.spT (.lf 26950621 26950621) (.lf 28333714 30452549)))) (.spT (.spC (.spT (.lf 15578061 16700518) (.lf 21595457 21595457)) (.spT (.lf 15555230 16669143) (.lf 21565194 21565194))) (.spC (.spT (.lf 26924515 26924515) (.lf 28319873 30421644)) (.spT (.lf 26898863 26898863) (.lf 28292243 30394015)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15522827 16633993) (.lf 21535344 21535344)) (.spT (.lf 15507713 16601497) (.lf 21505902 21505902))) (.spC (.spT (.lf 26873661 26873661) (.lf 28278401 30374409)) (.spT (.lf 26848903 26848903) (.lf 28264613 30346834)))) (.spT (.spC (.spT (.lf 15477454 16572391) (.lf 21476863 21476863)) (.spT (.lf 15462368 16539958) (.lf 21448222 21448222))) (.spC (.spT (.lf 26824583 26824583) (.lf 28244659 30318429)) (.spT (.lf 26800697 26800697) (.lf 28230854 30290820))))) (.spC (.spT (.spC (.spT (.lf 15432198 16512172) (.lf 21419975 21419975)) (.spT (.lf 15339570 16481136) (.lf 21392116 21392116))) (.spC (.spT (.lf 26777240 26777240) (.lf 28217103 30256275)) (.spT (.lf 26754206 26754206) (.lf 28203325 30242497)))) (.spT (.spC (.spT (.lf 15317119 16450867) (.lf 21364641 21364641)) (.spT (.lf 15302160 16418561) (.lf 21337546 21337546))) (.spC (.spT (.lf 26731590 26731590) (.lf 28175796 30214211)) (.spT (.lf 26709389 26709389) (.lf 28162045 30186709))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) c4_B2a_sub_111_p0 c4_B2a_sub_111_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) c4_B2a_sub_111_p2 c4_B2a_sub_111_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) c4_B2a_sub_111_p4 c4_B2a_sub_111_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) c4_B2a_sub_111_p6 c4_B2a_sub_111_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1256576805 1624848079) (.lf 1374716505 1807427615)) (.spT (.lf 1282574946 1604881253) (.lf 1518261795 1961152072))) (.spC (.lf 1821890298 2503540220) (.spT (.lf 1738588079 2316169300) (.lf 1846798955 2489306702)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17150982 17150982) (.lf 18870603 20391372)) (.spT (.lf 17128572 17128572) (.lf 18852229 20372997))) (.lf 28875241 31196301)) (.spT (.spT (.lf 17095197 17095197) (.lf 18787932 20352731)) (.lf 28832964 31141841))) (.spT (.spC (.spT (.lf 17051140 17051140) (.lf 18778776 20284447)) (.spT (.lf 17007584 17007584) (.lf 22256390 22256390))) (.spC (.lf 28776760 31061681) (.spT (.lf 27505195 27505195) (.lf 28748658 31075732))))) (.spC (.spT (.spC (.spT (.lf 16964521 16964521) (.lf 22217180 22217180)) (.spT (.lf 16921945 16921945) (.lf 22178501 22178501))) (.spC (.lf 28692508 30964761) (.spT (.lf 27435056 27435056) (.lf 28692508 30992781)))) (.spT (.spC (.spT (.lf 16879847 16879847) (.lf 22140343 22140343)) (.spT (.lf 16838223 16838223) (.lf 22102701 22102701))) (.spC (.lf 28636522 30873378) (.spT (.lf 27367180 27367180) (.lf 28636522 30915326)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16797064 16797064) (.lf 22065567 22065567)) (.spT (.lf 16756365 16756365) (.lf 22028935 22028935))) (.spC (.lf 28553087 30777431) (.spT (.lf 27301505 27301505) (.lf 28580971 30833199)))) (.spT (.spC (.spT (.lf 16716120 16716120) (.lf 21992798 21992798)) (.spT (.lf 16676321 16676321) (.lf 21957148 21957148))) (.spC (.lf 28483445 30683887) (.spT (.lf 27237975 27237975) (.lf 28539077 30767335))))) (.spC (.spT (.spC (.spT (.lf 16636964 16636964) (.lf 21921981 21921981)) (.spT (.lf 16598042 16598042) (.lf 21887288 21887288))) (.spC (.spT (.lf 27206997 27206997) (.lf 28519516 30735374)) (.spT (.lf 27176534 27176534) (.lf 28491679 30707536)))) (.spT (.spC (.spT (.lf 16559549 16559549) (.lf 21853065 21853065)) (.spT (.lf 16521480 16521480) (.lf 21819304 21819304))) (.spC (.spT (.lf 27146580 27146580) (.lf 28477726 30677855)) (.spT (.lf 27117129 27117129) (.lf 28463841 30636200))))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15803311 16971899) (.lf 21786001 21786001)) (.spT (.lf 15772475 16932552) (.lf 21753149 21753149))) (.spC (.spT (.lf 27088173 27088173) (.lf 28426772 30612944)) (.spT (.lf 27059707 27059707) (.lf 28412899 30571323)))) (.spT (.spC (.spT (.lf 15678129 16834347) (.lf 21720742 21720742)) (.spT (.lf 15655152 16865018) (.lf 21688775 21688775))) (.spC (.spT (.lf 27031725 27031725) (.lf 28385152 30547741)) (.spT (.lf 27004221 27004221) (.lf 28371305 30520048))))) (.spC (.spT (.spC (.spT (.lf 15623767 16761165) (.lf 21657242 21657242)) (.spT (.lf 15600891 16729729) (.lf 21626137 21626137))) (.spC (.spT (.lf 26977188 26977188) (.lf 28347556 30480232)) (.spT (.lf 26950621 26950621) (.lf 28333714 30452549)))) (.spT (.spC (.spT (.lf 15578061 16700518) (.lf 21595457 21595457)) (.spT (.lf 15555230 16669143) (.lf 21565194 21565194))) (.spC (.spT (.lf 26924515 26924515) (.lf 28319873 30421644)) (.spT (.lf 26898863 26898863) (.lf 28292243 30394015)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15522827 16633993) (.lf 21535344 21535344)) (.spT (.lf 15507713 16601497) (.lf 21505902 21505902))) (.spC (.spT (.lf 26873661 26873661) (.lf 28278401 30374409)) (.spT (.lf 26848903 26848903) (.lf 28264613 30346834)))) (.spT (.spC (.spT (.lf 15477454 16572391) (.lf 21476863 21476863)) (.spT (.lf 15462368 16539958) (.lf 21448222 21448222))) (.spC (.spT (.lf 26824583 26824583) (.lf 28244659 30318429)) (.spT (.lf 26800697 26800697) (.lf 28230854 30290820))))) (.spC (.spT (.spC (.spT (.lf 15432198 16512172) (.lf 21419975 21419975)) (.spT (.lf 15339570 16481136) (.lf 21392116 21392116))) (.spC (.spT (.lf 26777240 26777240) (.lf 28217103 30256275)) (.spT (.lf 26754206 26754206) (.lf 28203325 30242497)))) (.spT (.spC (.spT (.lf 15317119 16450867) (.lf 21364641 21364641)) (.spT (.lf 15302160 16418561) (.lf 21337546 21337546))) (.spC (.spT (.lf 26731590 26731590) (.lf 28175796 30214211)) (.spT (.lf 26709389 26709389) (.lf 28162045 30186709))))))) = true) :=
  ⟨c4_B2a_sub_108, c4_B2a_bot_s1_2, c4_B2a_sub_110, c4_B2a_sub_111⟩
