-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P00_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:29:19.870408+00:00
-- url     : https://prove2.me/submissions/7cbfd93d-7815-4f1f-8e20-58d0ba31fe85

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
import Definitions.hex_f0.hex_c6.Def_YuHalf_Cert_Data_C4_B9_Base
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

private theorem c4_B9_sub_5_p0 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 26433488 60679727) (.lf 26433488 60679727)) (.spC (.lf 25670984 58188879) (.lf 25670984 58188879))) (.spC (.spC (.lf 25081855 56272857) (.lf 25081855 56272857)) (.spC (.lf 24645227 54720402) (.lf 24645227 54720402)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_5_p1 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 24228903 53428618) (.lf 24228903 53428618)) (.spC (.lf 23969644 52344445) (.lf 23969644 52344445))) (.spC (.spC (.lf 23761164 51462474) (.lf 23761164 51462474)) (.spC (.lf 23530024 50676599) (.lf 23530024 50676599)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_5 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 26433488 60679727) (.lf 26433488 60679727)) (.spC (.lf 25670984 58188879) (.lf 25670984 58188879))) (.spC (.spC (.lf 25081855 56272857) (.lf 25081855 56272857)) (.spC (.lf 24645227 54720402) (.lf 24645227 54720402)))) (.spC (.spC (.spC (.lf 24228903 53428618) (.lf 24228903 53428618)) (.spC (.lf 23969644 52344445) (.lf 23969644 52344445))) (.spC (.spC (.lf 23761164 51462474) (.lf 23761164 51462474)) (.spC (.lf 23530024 50676599) (.lf 23530024 50676599))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B9_sub_5_p0 c4_B9_sub_5_p1)

private theorem c4_B9_sub_6_p0 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 43596336 100240487) (.lf 43596336 100240487)) (.spC (.lf 42921731 97626393) (.lf 42921731 97626393))) (.spC (.spC (.lf 42423917 95549835) (.lf 42423917 95549835)) (.spC (.lf 42175824 93978579) (.lf 42175824 93978579)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_6_p1 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 41935214 92711900) (.lf 41935214 92711900)) (.lf 41771724 91608342)) (.spC (.lf 41690297 90344799) (.lf 41690297 90344799))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_6 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 43596336 100240487) (.lf 43596336 100240487)) (.spC (.lf 42921731 97626393) (.lf 42921731 97626393))) (.spC (.spC (.lf 42423917 95549835) (.lf 42423917 95549835)) (.spC (.lf 42175824 93978579) (.lf 42175824 93978579)))) (.spC (.spC (.spC (.lf 41935214 92711900) (.lf 41935214 92711900)) (.lf 41771724 91608342)) (.spC (.lf 41690297 90344799) (.lf 41690297 90344799)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B9_sub_6_p0 c4_B9_sub_6_p1)

theorem c4_B9_sub_7 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 77391810 178354047) (.lf 77391810 178354047)) (.spC (.lf 77090675 173837016) (.lf 77090675 173837016))) (.spC (.spC (.lf 77240654 171055042) (.lf 77240654 171055042)) (.spC (.lf 77694122 169392327) (.lf 77694122 169392327)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_8 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 145436007 339620919) (.lf 145436007 339620919)) (.spC (.lf 146147534 334071013) (.lf 146147534 334071013))) (.spC (.spC (.lf 147428282 331057135) (.lf 147428282 331057135)) (.lf 148443029 330042388))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_9 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 235842403 557509454) (.lf 279516922 668879477)) (.lf 280613067 665042971)) (.spC (.lf 287267923 656724401) (.lf 287267923 656724401))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_10 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 456715862 1113280360) (.lf 541292874 1341638291)) (.lf 548795944 1336278956)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_11 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 882328019 2242525564) (.lf 1036128316 2679642198)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_bot_s0_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B9_sub_13_p0 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13179173 28192513) (.lf 16220520 34718738)) (.spT (.lf 13076810 27896744) (.lf 16094536 34372280))) (.spC (.spT (.lf 12912070 27570401) (.lf 15968551 34057625)) (.spT (.lf 12762195 27195531) (.lf 15859816 33762486)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_13_p1 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12669664 26950340) (.lf 15744825 33469682)) (.spT (.lf 12454897 26599553) (.lf 15629675 33193322))) (.spC (.spT (.lf 12382248 26348682) (.lf 15538507 32903990)) (.spT (.lf 12297933 26121244) (.lf 15432700 32631915)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_13_p2 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12214973 25792244) (.lf 15328594 32378749)) (.spT (.lf 12143610 25576989) (.lf 15239041 32125014))) (.spC (.spT (.lf 12060908 25369326) (.lf 15135257 31872757)) (.spT (.lf 11996254 25175537) (.lf 15054122 31644105)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_13_p3 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11803627 24858214) (.lf 14959052 31402800)) (.spT (.lf 11734667 24677963) (.lf 14871658 31184313))) (.spC (.spT (.lf 11671789 24372767) (.lf 14791970 30959816)) (.spT (.lf 11609312 24199283) (.lf 14712792 30751073)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_13_p4 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11433306 24022029) (.lf 14634632 30539014)) (.spT (.lf 11377588 23740320) (.lf 14563313 30339321))) (.spC (.spT (.lf 11311116 23580344) (.lf 14478229 30140791)) (.spT (.lf 11256048 23414918) (.lf 14407741 29943425)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_13_p5 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11200951 23263965) (.lf 14337217 29760517)) (.spT (.lf 11146418 22988686) (.lf 14267415 29565073))) (.spC (.spT (.lf 11092204 22840354) (.lf 14198021 29384754)) (.spT (.lf 10927819 22595937) (.lf 14128897 29218857)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_13_p6 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10875273 22450252) (.lf 14060959 29041327)) (.spT (.lf 10832875 22311493) (.lf 14006141 28876871))) (.spC (.spT (.lf 10681644 22173326) (.lf 13951536 28713109)) (.spT (.lf 10629590 22042021) (.lf 13883546 28549933)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_13_p7 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10588256 21918756) (.lf 13829559 28401362)) (.spT (.lf 10546977 21567035) (.lf 13775643 28239612))) (.spC (.spT (.lf 10505857 21552664) (.lf 13721936 28092024)) (.spT (.lf 10464899 21337632) (.lf 13668439 27958282)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_13 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 13179173 28192513) (.lf 16220520 34718738)) (.spT (.lf 13076810 27896744) (.lf 16094536 34372280))) (.spC (.spT (.lf 12912070 27570401) (.lf 15968551 34057625)) (.spT (.lf 12762195 27195531) (.lf 15859816 33762486)))) (.spC (.spC (.spT (.lf 12669664 26950340) (.lf 15744825 33469682)) (.spT (.lf 12454897 26599553) (.lf 15629675 33193322))) (.spC (.spT (.lf 12382248 26348682) (.lf 15538507 32903990)) (.spT (.lf 12297933 26121244) (.lf 15432700 32631915))))) (.spC (.spC (.spC (.spT (.lf 12214973 25792244) (.lf 15328594 32378749)) (.spT (.lf 12143610 25576989) (.lf 15239041 32125014))) (.spC (.spT (.lf 12060908 25369326) (.lf 15135257 31872757)) (.spT (.lf 11996254 25175537) (.lf 15054122 31644105)))) (.spC (.spC (.spT (.lf 11803627 24858214) (.lf 14959052 31402800)) (.spT (.lf 11734667 24677963) (.lf 14871658 31184313))) (.spC (.spT (.lf 11671789 24372767) (.lf 14791970 30959816)) (.spT (.lf 11609312 24199283) (.lf 14712792 30751073)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11433306 24022029) (.lf 14634632 30539014)) (.spT (.lf 11377588 23740320) (.lf 14563313 30339321))) (.spC (.spT (.lf 11311116 23580344) (.lf 14478229 30140791)) (.spT (.lf 11256048 23414918) (.lf 14407741 29943425)))) (.spC (.spC (.spT (.lf 11200951 23263965) (.lf 14337217 29760517)) (.spT (.lf 11146418 22988686) (.lf 14267415 29565073))) (.spC (.spT (.lf 11092204 22840354) (.lf 14198021 29384754)) (.spT (.lf 10927819 22595937) (.lf 14128897 29218857))))) (.spC (.spC (.spC (.spT (.lf 10875273 22450252) (.lf 14060959 29041327)) (.spT (.lf 10832875 22311493) (.lf 14006141 28876871))) (.spC (.spT (.lf 10681644 22173326) (.lf 13951536 28713109)) (.spT (.lf 10629590 22042021) (.lf 13883546 28549933)))) (.spC (.spC (.spT (.lf 10588256 21918756) (.lf 13829559 28401362)) (.spT (.lf 10546977 21567035) (.lf 13775643 28239612))) (.spC (.spT (.lf 10505857 21552664) (.lf 13721936 28092024)) (.spT (.lf 10464899 21337632) (.lf 13668439 27958282))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) c4_B9_sub_13_p0 c4_B9_sub_13_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) c4_B9_sub_13_p2 c4_B9_sub_13_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) c4_B9_sub_13_p4 c4_B9_sub_13_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) c4_B9_sub_13_p6 c4_B9_sub_13_p7)))

private theorem c4_B9_sub_14_p0 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10371289 21220333) (.lf 13615640 27815409)) (.spT (.lf 10330855 21113339) (.lf 13562558 27682703))) (.spC (.spT (.lf 10237962 20901526) (.lf 13509888 27550924)) (.spT (.lf 10198048 20769440) (.lf 13457218 27392914)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_14_p1 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10167956 20669960) (.lf 13417509 27273890)) (.spT (.lf 10128353 20565034) (.lf 13365250 27143243))) (.spC (.spT (.lf 10098651 20427777) (.lf 13326055 27038750)) (.spT (.lf 10007428 20258827) (.lf 13274102 26895878)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_14_p2 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9973974 20166163) (.lf 13229727 26781026)) (.spT (.lf 9939933 20059732) (.lf 13184574 26652019))) (.spC (.spT (.lf 9859470 19924808) (.lf 13145960 26549139)) (.spT (.lf 9821031 19796980) (.lf 13094709 26446637)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_14_p3 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 9801839 19681966) (.lf 13069119 26318628)) (.spT (.spC (.lf 9768402 19602703) (.lf 9768402 19602703)) (.lf 13024536 26216725))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_14_p4 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 9735076 19523661) (.lf 9678035 19466620)) (.lf 12980102 26115119)) (.spT (.spC (.lf 9605473 19327871) (.spT (.lf 7985605 16041233) (.lf 9642995 19356012))) (.lf 12942111 26001147))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_14 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 10371289 21220333) (.lf 13615640 27815409)) (.spT (.lf 10330855 21113339) (.lf 13562558 27682703))) (.spC (.spT (.lf 10237962 20901526) (.lf 13509888 27550924)) (.spT (.lf 10198048 20769440) (.lf 13457218 27392914)))) (.spC (.spC (.spT (.lf 10167956 20669960) (.lf 13417509 27273890)) (.spT (.lf 10128353 20565034) (.lf 13365250 27143243))) (.spC (.spT (.lf 10098651 20427777) (.lf 13326055 27038750)) (.spT (.lf 10007428 20258827) (.lf 13274102 26895878))))) (.spC (.spC (.spC (.spT (.lf 9973974 20166163) (.lf 13229727 26781026)) (.spT (.lf 9939933 20059732) (.lf 13184574 26652019))) (.spC (.spT (.lf 9859470 19924808) (.lf 13145960 26549139)) (.spT (.lf 9821031 19796980) (.lf 13094709 26446637)))) (.spC (.spC (.spT (.lf 9801839 19681966) (.lf 13069119 26318628)) (.spT (.spC (.lf 9768402 19602703) (.lf 9768402 19602703)) (.lf 13024536 26216725))) (.spC (.spT (.spC (.lf 9735076 19523661) (.lf 9678035 19466620)) (.lf 12980102 26115119)) (.spT (.spC (.lf 9605473 19327871) (.spT (.lf 7985605 16041233) (.lf 9642995 19356012))) (.lf 12942111 26001147)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) c4_B9_sub_14_p0 c4_B9_sub_14_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) c4_B9_sub_14_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩) (by decide +kernel) c4_B9_sub_14_p3 c4_B9_sub_14_p4)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 26433488 60679727) (.lf 26433488 60679727)) (.spC (.lf 25670984 58188879) (.lf 25670984 58188879))) (.spC (.spC (.lf 25081855 56272857) (.lf 25081855 56272857)) (.spC (.lf 24645227 54720402) (.lf 24645227 54720402)))) (.spC (.spC (.spC (.lf 24228903 53428618) (.lf 24228903 53428618)) (.spC (.lf 23969644 52344445) (.lf 23969644 52344445))) (.spC (.spC (.lf 23761164 51462474) (.lf 23761164 51462474)) (.spC (.lf 23530024 50676599) (.lf 23530024 50676599))))) = true) ∧
    (evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 43596336 100240487) (.lf 43596336 100240487)) (.spC (.lf 42921731 97626393) (.lf 42921731 97626393))) (.spC (.spC (.lf 42423917 95549835) (.lf 42423917 95549835)) (.spC (.lf 42175824 93978579) (.lf 42175824 93978579)))) (.spC (.spC (.spC (.lf 41935214 92711900) (.lf 41935214 92711900)) (.lf 41771724 91608342)) (.spC (.lf 41690297 90344799) (.lf 41690297 90344799)))) = true) ∧
    (evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 77391810 178354047) (.lf 77391810 178354047)) (.spC (.lf 77090675 173837016) (.lf 77090675 173837016))) (.spC (.spC (.lf 77240654 171055042) (.lf 77240654 171055042)) (.spC (.lf 77694122 169392327) (.lf 77694122 169392327)))) = true) ∧
    (evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 145436007 339620919) (.lf 145436007 339620919)) (.spC (.lf 146147534 334071013) (.lf 146147534 334071013))) (.spC (.spC (.lf 147428282 331057135) (.lf 147428282 331057135)) (.lf 148443029 330042388))) = true) ∧
    (evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 235842403 557509454) (.lf 279516922 668879477)) (.lf 280613067 665042971)) (.spC (.lf 287267923 656724401) (.lf 287267923 656724401))) = true) ∧
    (evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 456715862 1113280360) (.lf 541292874 1341638291)) (.lf 548795944 1336278956)) = true) ∧
    (evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 882328019 2242525564) (.lf 1036128316 2679642198)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 13179173 28192513) (.lf 16220520 34718738)) (.spT (.lf 13076810 27896744) (.lf 16094536 34372280))) (.spC (.spT (.lf 12912070 27570401) (.lf 15968551 34057625)) (.spT (.lf 12762195 27195531) (.lf 15859816 33762486)))) (.spC (.spC (.spT (.lf 12669664 26950340) (.lf 15744825 33469682)) (.spT (.lf 12454897 26599553) (.lf 15629675 33193322))) (.spC (.spT (.lf 12382248 26348682) (.lf 15538507 32903990)) (.spT (.lf 12297933 26121244) (.lf 15432700 32631915))))) (.spC (.spC (.spC (.spT (.lf 12214973 25792244) (.lf 15328594 32378749)) (.spT (.lf 12143610 25576989) (.lf 15239041 32125014))) (.spC (.spT (.lf 12060908 25369326) (.lf 15135257 31872757)) (.spT (.lf 11996254 25175537) (.lf 15054122 31644105)))) (.spC (.spC (.spT (.lf 11803627 24858214) (.lf 14959052 31402800)) (.spT (.lf 11734667 24677963) (.lf 14871658 31184313))) (.spC (.spT (.lf 11671789 24372767) (.lf 14791970 30959816)) (.spT (.lf 11609312 24199283) (.lf 14712792 30751073)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11433306 24022029) (.lf 14634632 30539014)) (.spT (.lf 11377588 23740320) (.lf 14563313 30339321))) (.spC (.spT (.lf 11311116 23580344) (.lf 14478229 30140791)) (.spT (.lf 11256048 23414918) (.lf 14407741 29943425)))) (.spC (.spC (.spT (.lf 11200951 23263965) (.lf 14337217 29760517)) (.spT (.lf 11146418 22988686) (.lf 14267415 29565073))) (.spC (.spT (.lf 11092204 22840354) (.lf 14198021 29384754)) (.spT (.lf 10927819 22595937) (.lf 14128897 29218857))))) (.spC (.spC (.spC (.spT (.lf 10875273 22450252) (.lf 14060959 29041327)) (.spT (.lf 10832875 22311493) (.lf 14006141 28876871))) (.spC (.spT (.lf 10681644 22173326) (.lf 13951536 28713109)) (.spT (.lf 10629590 22042021) (.lf 13883546 28549933)))) (.spC (.spC (.spT (.lf 10588256 21918756) (.lf 13829559 28401362)) (.spT (.lf 10546977 21567035) (.lf 13775643 28239612))) (.spC (.spT (.lf 10505857 21552664) (.lf 13721936 28092024)) (.spT (.lf 10464899 21337632) (.lf 13668439 27958282))))))) = true) ∧
    (evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 10371289 21220333) (.lf 13615640 27815409)) (.spT (.lf 10330855 21113339) (.lf 13562558 27682703))) (.spC (.spT (.lf 10237962 20901526) (.lf 13509888 27550924)) (.spT (.lf 10198048 20769440) (.lf 13457218 27392914)))) (.spC (.spC (.spT (.lf 10167956 20669960) (.lf 13417509 27273890)) (.spT (.lf 10128353 20565034) (.lf 13365250 27143243))) (.spC (.spT (.lf 10098651 20427777) (.lf 13326055 27038750)) (.spT (.lf 10007428 20258827) (.lf 13274102 26895878))))) (.spC (.spC (.spC (.spT (.lf 9973974 20166163) (.lf 13229727 26781026)) (.spT (.lf 9939933 20059732) (.lf 13184574 26652019))) (.spC (.spT (.lf 9859470 19924808) (.lf 13145960 26549139)) (.spT (.lf 9821031 19796980) (.lf 13094709 26446637)))) (.spC (.spC (.spT (.lf 9801839 19681966) (.lf 13069119 26318628)) (.spT (.spC (.lf 9768402 19602703) (.lf 9768402 19602703)) (.lf 13024536 26216725))) (.spC (.spT (.spC (.lf 9735076 19523661) (.lf 9678035 19466620)) (.lf 12980102 26115119)) (.spT (.spC (.lf 9605473 19327871) (.spT (.lf 7985605 16041233) (.lf 9642995 19356012))) (.lf 12942111 26001147)))))) = true) :=
  ⟨c4_B9_sub_5, c4_B9_sub_6, c4_B9_sub_7, c4_B9_sub_8, c4_B9_sub_9, c4_B9_sub_10, c4_B9_sub_11, c4_B9_bot_s0_2, c4_B9_sub_13, c4_B9_sub_14⟩
