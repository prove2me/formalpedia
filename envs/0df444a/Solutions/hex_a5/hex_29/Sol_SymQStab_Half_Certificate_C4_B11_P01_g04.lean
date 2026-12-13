-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P01_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:38:52.510464+00:00
-- url     : https://prove2.me/submissions/c9e1a9cc-ef49-41bf-94c2-26a18cd11e87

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
import Definitions.hex_b6.hex_bf.Def_YuHalf_Cert_Data_C4_B11_Base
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

private theorem c4_B11_sub_53_p0 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 97309340 170159994) (.lf 114271519 200513366)) (.spT (.lf 95736654 165862355) (.lf 112942781 195862781))) (.spC (.spT (.lf 94291997 162922446) (.lf 110728216 191469564)) (.spT (.lf 92107626 159318569) (.lf 108163084 188049388)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_53_p1 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 91298642 156313824) (.lf 107213085 184792300)) (.spT (.lf 90765771 154288261) (.lf 106587327 181767806))) (.spC (.spT (.lf 90236349 151859448) (.lf 105965620 179178710)) (.spT (.lf 89059921 149487228) (.lf 105552499 176699982)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_53_p2 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 88745270 147436304) (.lf 105179579 174552914)) (.spT (.lf 88895437 145977478) (.lf 104872036 172605144))) (.spC (.spT (.lf 88765473 144226855) (.lf 104718715 170815591)) (.spT (.lf 88678830 143026035) (.lf 104616500 169180160)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_53_p3 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 88592483 141626029) (.lf 104514634 167754688)) (.spT (.lf 88549204 140668303) (.lf 104463577 166376136))) (.spC (.spT (.lf 88227303 139519909) (.lf 104565692 165252872)) (.spT (.lf 88313462 138371515) (.lf 104667807 164129608)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_53 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 97309340 170159994) (.lf 114271519 200513366)) (.spT (.lf 95736654 165862355) (.lf 112942781 195862781))) (.spC (.spT (.lf 94291997 162922446) (.lf 110728216 191469564)) (.spT (.lf 92107626 159318569) (.lf 108163084 188049388)))) (.spC (.spC (.spT (.lf 91298642 156313824) (.lf 107213085 184792300)) (.spT (.lf 90765771 154288261) (.lf 106587327 181767806))) (.spC (.spT (.lf 90236349 151859448) (.lf 105965620 179178710)) (.spT (.lf 89059921 149487228) (.lf 105552499 176699982))))) (.spC (.spC (.spC (.spT (.lf 88745270 147436304) (.lf 105179579 174552914)) (.spT (.lf 88895437 145977478) (.lf 104872036 172605144))) (.spC (.spT (.lf 88765473 144226855) (.lf 104718715 170815591)) (.spT (.lf 88678830 143026035) (.lf 104616500 169180160)))) (.spC (.spC (.spT (.lf 88592483 141626029) (.lf 104514634 167754688)) (.spT (.lf 88549204 140668303) (.lf 104463577 166376136))) (.spC (.spT (.lf 88227303 139519909) (.lf 104565692 165252872)) (.spT (.lf 88313462 138371515) (.lf 104667807 164129608)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B11_sub_53_p0 c4_B11_sub_53_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B11_sub_53_p2 c4_B11_sub_53_p3))

private theorem c4_B11_sub_54_p0 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 181178298 318513876) (.lf 214729834 378906642)) (.spT (.lf 175465469 306051877) (.lf 208926325 364812406))) (.spC (.spT (.lf 171668896 295795389) (.lf 203459432 352223591)) (.spT (.lf 170332951 287127211) (.lf 201876090 342327704)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_54_p1 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 168743697 280485809) (.lf 200922727 334640762)) (.spT (.lf 168250294 274964289) (.lf 200335234 328178336))) (.spC (.spT (.lf 169032854 271252094) (.lf 200335234 322901021)) (.spT (.lf 168743697 266988177) (.lf 200922727 318788568)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_54 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 181178298 318513876) (.lf 214729834 378906642)) (.spT (.lf 175465469 306051877) (.lf 208926325 364812406))) (.spC (.spT (.lf 171668896 295795389) (.lf 203459432 352223591)) (.spT (.lf 170332951 287127211) (.lf 201876090 342327704)))) (.spC (.spC (.spT (.lf 168743697 280485809) (.lf 200922727 334640762)) (.spT (.lf 168250294 274964289) (.lf 200335234 328178336))) (.spC (.spT (.lf 169032854 271252094) (.lf 200335234 322901021)) (.spT (.lf 168743697 266988177) (.lf 200922727 318788568))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B11_sub_54_p0 c4_B11_sub_54_p1)

private theorem c4_B11_sub_55_p0 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 344490001 609538028) (.lf 344490001 609538028)) (.lf 408284446 727557751)) (.spT (.lf 327958420 570195100) (.lf 390499328 681548424))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_55_p1 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 327011523 544854402) (.lf 387569213 650830359)) (.spT (.lf 326133319 527621481) (.lf 388326184 630770624))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_55 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 344490001 609538028) (.lf 344490001 609538028)) (.lf 408284446 727557751)) (.spT (.lf 327958420 570195100) (.lf 390499328 681548424))) (.spC (.spT (.lf 327011523 544854402) (.lf 387569213 650830359)) (.spT (.lf 326133319 527621481) (.lf 388326184 630770624)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B11_sub_55_p0 c4_B11_sub_55_p1)

theorem c4_B11_sub_56 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 649084940 1161103740) (.lf 649084940 1161103740)) (.lf 769285855 1389485478)) (.spT (.spC (.lf 627612376 1058850594) (.lf 627612376 1058850594)) (.lf 743836890 1265149106))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_57 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1186483833 2157350393) (.lf 1179531780 2076243100)) (.spC (.lf 1598457386 2953832596) (.lf 1598457386 2953832596))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_bot_s1_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B11_sub_59_p0 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 15722023 24269794) (.lf 15629902 24223734)) (.lf 19729598 30589431)) (.spT (.spC (.lf 15537509 24166635) (.spT (.lf 13543844 20940639) (.lf 15583029 24105942))) (.lf 19691101 30473941))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_59_p1 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13523979 20881327) (.lf 15560173 24041987)) (.spT (.lf 13497667 20811735) (.lf 15529900 23996578))) (.lf 19643092 30349051)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_59_p2 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13460660 20749486) (.lf 15522203 23932751)) (.spT (.lf 13434472 20710440) (.lf 15492004 23857254))) (.lf 19595159 30224425)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_59_p3 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13414779 20642899) (.lf 15469295 23815313)) (.spT (.lf 13395177 20587255) (.lf 15446690 23755033))) (.lf 19556905 30109774)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_59_p4 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13369040 20536478) (.lf 15416550 23698075)) (.spT (.lf 13355997 20517001) (.lf 15401510 23645433))) (.lf 19518745 29995295)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_59_p5 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13329961 20461035) (.lf 15371487 23583369)) (.spT (.lf 13310454 20413116) (.lf 15348992 23530881))) (.lf 19461691 29862181)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_59_p6 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13297462 20366977) (.lf 15334010 23481698)) (.spT (.lf 13277993 20311668) (.lf 15311559 23421829))) (.lf 19423717 29748259)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_59_p7 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13252245 20209374) (.lf 15281868 23373198)) (.spT (.lf 13239290 20160183) (.lf 15266929 23320914))) (.lf 19386051 29635077)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_59_p8 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13219922 20108375) (.lf 15244595 23264482)) (.spT (.lf 13200529 20068278) (.lf 15222231 23219755))) (.lf 19348225 29521597)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_59_p9 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13128271 20002041) (.lf 15207409 23150450)) (.spT (.lf 13102580 19963562) (.lf 15177649 23105810))) (.lf 19310472 29427179)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_59_p10 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13089835 19925320) (.lf 15162885 23064512)) (.spT (.lf 13077014 19868991) (.lf 15148034 23005108))) (.lf 19272793 29314142)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_59_p11 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13050547 19827808) (.lf 15117376 22957578)) (.spT (.lf 13031449 19780768) (.lf 15095253 22905957))) (.lf 19235187 29201360)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_59_p12 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13012375 19731844) (.lf 15073159 22852459)) (.spT (.lf 12999668 19690732) (.lf 15058439 22808300))) (.lf 19197655 29107530)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_59_p13 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12980644 19646591) (.lf 15036402 22759597)) (.spT (.lf 12961620 19599735) (.lf 15014365 22708178))) (.lf 19160196 28995117)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_59_p14 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12890394 19492299) (.lf 14999731 22656305)) (.spT (.lf 12877794 19451405) (.lf 14985069 22612318))) (.lf 19122810 28901652)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_59 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 15722023 24269794) (.lf 15629902 24223734)) (.lf 19729598 30589431)) (.spT (.spC (.lf 15537509 24166635) (.spT (.lf 13543844 20940639) (.lf 15583029 24105942))) (.lf 19691101 30473941))) (.spC (.spT (.spC (.spT (.lf 13523979 20881327) (.lf 15560173 24041987)) (.spT (.lf 13497667 20811735) (.lf 15529900 23996578))) (.lf 19643092 30349051)) (.spT (.spC (.spT (.lf 13460660 20749486) (.lf 15522203 23932751)) (.spT (.lf 13434472 20710440) (.lf 15492004 23857254))) (.lf 19595159 30224425)))) (.spC (.spC (.spT (.spC (.spT (.lf 13414779 20642899) (.lf 15469295 23815313)) (.spT (.lf 13395177 20587255) (.lf 15446690 23755033))) (.lf 19556905 30109774)) (.spT (.spC (.spT (.lf 13369040 20536478) (.lf 15416550 23698075)) (.spT (.lf 13355997 20517001) (.lf 15401510 23645433))) (.lf 19518745 29995295))) (.spC (.spT (.spC (.spT (.lf 13329961 20461035) (.lf 15371487 23583369)) (.spT (.lf 13310454 20413116) (.lf 15348992 23530881))) (.lf 19461691 29862181)) (.spT (.spC (.spT (.lf 13297462 20366977) (.lf 15334010 23481698)) (.spT (.lf 13277993 20311668) (.lf 15311559 23421829))) (.lf 19423717 29748259))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13252245 20209374) (.lf 15281868 23373198)) (.spT (.lf 13239290 20160183) (.lf 15266929 23320914))) (.lf 19386051 29635077)) (.spT (.spC (.spT (.lf 13219922 20108375) (.lf 15244595 23264482)) (.spT (.lf 13200529 20068278) (.lf 15222231 23219755))) (.lf 19348225 29521597))) (.spC (.spT (.spC (.spT (.lf 13128271 20002041) (.lf 15207409 23150450)) (.spT (.lf 13102580 19963562) (.lf 15177649 23105810))) (.lf 19310472 29427179)) (.spT (.spC (.spT (.lf 13089835 19925320) (.lf 15162885 23064512)) (.spT (.lf 13077014 19868991) (.lf 15148034 23005108))) (.lf 19272793 29314142)))) (.spC (.spC (.spT (.spC (.spT (.lf 13050547 19827808) (.lf 15117376 22957578)) (.spT (.lf 13031449 19780768) (.lf 15095253 22905957))) (.lf 19235187 29201360)) (.spT (.spC (.spT (.lf 13012375 19731844) (.lf 15073159 22852459)) (.spT (.lf 12999668 19690732) (.lf 15058439 22808300))) (.lf 19197655 29107530))) (.spC (.spT (.spC (.spT (.lf 12980644 19646591) (.lf 15036402 22759597)) (.spT (.lf 12961620 19599735) (.lf 15014365 22708178))) (.lf 19160196 28995117)) (.spT (.spC (.spT (.lf 12890394 19492299) (.lf 14999731 22656305)) (.spT (.lf 12877794 19451405) (.lf 14985069 22612318))) (.lf 19122810 28901652)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) c4_B11_sub_59_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩) (by decide +kernel) c4_B11_sub_59_p1 c4_B11_sub_59_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) c4_B11_sub_59_p3 c4_B11_sub_59_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) c4_B11_sub_59_p5 c4_B11_sub_59_p6))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) c4_B11_sub_59_p7 c4_B11_sub_59_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) c4_B11_sub_59_p9 c4_B11_sub_59_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) c4_B11_sub_59_p11 c4_B11_sub_59_p12) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) c4_B11_sub_59_p13 c4_B11_sub_59_p14))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 97309340 170159994) (.lf 114271519 200513366)) (.spT (.lf 95736654 165862355) (.lf 112942781 195862781))) (.spC (.spT (.lf 94291997 162922446) (.lf 110728216 191469564)) (.spT (.lf 92107626 159318569) (.lf 108163084 188049388)))) (.spC (.spC (.spT (.lf 91298642 156313824) (.lf 107213085 184792300)) (.spT (.lf 90765771 154288261) (.lf 106587327 181767806))) (.spC (.spT (.lf 90236349 151859448) (.lf 105965620 179178710)) (.spT (.lf 89059921 149487228) (.lf 105552499 176699982))))) (.spC (.spC (.spC (.spT (.lf 88745270 147436304) (.lf 105179579 174552914)) (.spT (.lf 88895437 145977478) (.lf 104872036 172605144))) (.spC (.spT (.lf 88765473 144226855) (.lf 104718715 170815591)) (.spT (.lf 88678830 143026035) (.lf 104616500 169180160)))) (.spC (.spC (.spT (.lf 88592483 141626029) (.lf 104514634 167754688)) (.spT (.lf 88549204 140668303) (.lf 104463577 166376136))) (.spC (.spT (.lf 88227303 139519909) (.lf 104565692 165252872)) (.spT (.lf 88313462 138371515) (.lf 104667807 164129608)))))) = true) ∧
    (evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 181178298 318513876) (.lf 214729834 378906642)) (.spT (.lf 175465469 306051877) (.lf 208926325 364812406))) (.spC (.spT (.lf 171668896 295795389) (.lf 203459432 352223591)) (.spT (.lf 170332951 287127211) (.lf 201876090 342327704)))) (.spC (.spC (.spT (.lf 168743697 280485809) (.lf 200922727 334640762)) (.spT (.lf 168250294 274964289) (.lf 200335234 328178336))) (.spC (.spT (.lf 169032854 271252094) (.lf 200335234 322901021)) (.spT (.lf 168743697 266988177) (.lf 200922727 318788568))))) = true) ∧
    (evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 344490001 609538028) (.lf 344490001 609538028)) (.lf 408284446 727557751)) (.spT (.lf 327958420 570195100) (.lf 390499328 681548424))) (.spC (.spT (.lf 327011523 544854402) (.lf 387569213 650830359)) (.spT (.lf 326133319 527621481) (.lf 388326184 630770624)))) = true) ∧
    (evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 649084940 1161103740) (.lf 649084940 1161103740)) (.lf 769285855 1389485478)) (.spT (.spC (.lf 627612376 1058850594) (.lf 627612376 1058850594)) (.lf 743836890 1265149106))) = true) ∧
    (evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1186483833 2157350393) (.lf 1179531780 2076243100)) (.spC (.lf 1598457386 2953832596) (.lf 1598457386 2953832596))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 15722023 24269794) (.lf 15629902 24223734)) (.lf 19729598 30589431)) (.spT (.spC (.lf 15537509 24166635) (.spT (.lf 13543844 20940639) (.lf 15583029 24105942))) (.lf 19691101 30473941))) (.spC (.spT (.spC (.spT (.lf 13523979 20881327) (.lf 15560173 24041987)) (.spT (.lf 13497667 20811735) (.lf 15529900 23996578))) (.lf 19643092 30349051)) (.spT (.spC (.spT (.lf 13460660 20749486) (.lf 15522203 23932751)) (.spT (.lf 13434472 20710440) (.lf 15492004 23857254))) (.lf 19595159 30224425)))) (.spC (.spC (.spT (.spC (.spT (.lf 13414779 20642899) (.lf 15469295 23815313)) (.spT (.lf 13395177 20587255) (.lf 15446690 23755033))) (.lf 19556905 30109774)) (.spT (.spC (.spT (.lf 13369040 20536478) (.lf 15416550 23698075)) (.spT (.lf 13355997 20517001) (.lf 15401510 23645433))) (.lf 19518745 29995295))) (.spC (.spT (.spC (.spT (.lf 13329961 20461035) (.lf 15371487 23583369)) (.spT (.lf 13310454 20413116) (.lf 15348992 23530881))) (.lf 19461691 29862181)) (.spT (.spC (.spT (.lf 13297462 20366977) (.lf 15334010 23481698)) (.spT (.lf 13277993 20311668) (.lf 15311559 23421829))) (.lf 19423717 29748259))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13252245 20209374) (.lf 15281868 23373198)) (.spT (.lf 13239290 20160183) (.lf 15266929 23320914))) (.lf 19386051 29635077)) (.spT (.spC (.spT (.lf 13219922 20108375) (.lf 15244595 23264482)) (.spT (.lf 13200529 20068278) (.lf 15222231 23219755))) (.lf 19348225 29521597))) (.spC (.spT (.spC (.spT (.lf 13128271 20002041) (.lf 15207409 23150450)) (.spT (.lf 13102580 19963562) (.lf 15177649 23105810))) (.lf 19310472 29427179)) (.spT (.spC (.spT (.lf 13089835 19925320) (.lf 15162885 23064512)) (.spT (.lf 13077014 19868991) (.lf 15148034 23005108))) (.lf 19272793 29314142)))) (.spC (.spC (.spT (.spC (.spT (.lf 13050547 19827808) (.lf 15117376 22957578)) (.spT (.lf 13031449 19780768) (.lf 15095253 22905957))) (.lf 19235187 29201360)) (.spT (.spC (.spT (.lf 13012375 19731844) (.lf 15073159 22852459)) (.spT (.lf 12999668 19690732) (.lf 15058439 22808300))) (.lf 19197655 29107530))) (.spC (.spT (.spC (.spT (.lf 12980644 19646591) (.lf 15036402 22759597)) (.spT (.lf 12961620 19599735) (.lf 15014365 22708178))) (.lf 19160196 28995117)) (.spT (.spC (.spT (.lf 12890394 19492299) (.lf 14999731 22656305)) (.spT (.lf 12877794 19451405) (.lf 14985069 22612318))) (.lf 19122810 28901652)))))) = true) :=
  ⟨c4_B11_sub_53, c4_B11_sub_54, c4_B11_sub_55, c4_B11_sub_56, c4_B11_sub_57, c4_B11_bot_s1_1, c4_B11_sub_59⟩
