-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P03_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:52:10.667985+00:00
-- url     : https://prove2.me/submissions/e5942f7d-23bc-4b12-8629-8f836b997c7a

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

private theorem c4_B4_sub_77_p0 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 204675604 254223278) (.lf 242578493 301601890)) (.spT (.lf 204875580 252280917) (.lf 242815502 299705820))) (.spC (.spT (.lf 205375520 250861526) (.lf 243408024 298402156)) (.spT (.lf 205977795 250247169) (.lf 244121831 297450414)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_77_p1 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 206776347 249818013) (.lf 245068263 296725611)) (.spT (.lf 207787973 249228835) (.lf 246267228 296365921))) (.spC (.spT (.lf 208525262 248951118) (.lf 247714464 296365215)) (.spT (.lf 210339695 248891885) (.lf 249291491 296607834)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_77 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 204675604 254223278) (.lf 242578493 301601890)) (.spT (.lf 204875580 252280917) (.lf 242815502 299705820))) (.spC (.spT (.lf 205375520 250861526) (.lf 243408024 298402156)) (.spT (.lf 205977795 250247169) (.lf 244121831 297450414)))) (.spC (.spC (.spT (.lf 206776347 249818013) (.lf 245068263 296725611)) (.spT (.lf 207787973 249228835) (.lf 246267228 296365921))) (.spC (.spT (.lf 208525262 248951118) (.lf 247714464 296365215)) (.spT (.lf 210339695 248891885) (.lf 249291491 296607834))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B4_sub_77_p0 c4_B4_sub_77_p1)

private theorem c4_B4_sub_78_p0 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 392087964 491966308) (.lf 392087964 491966308)) (.lf 464696847 588173077)) (.spT (.spC (.lf 393476911 487312803) (.lf 393476911 487312803)) (.lf 540460166 678117152))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_78_p1 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 396788261 485358401) (.lf 396788261 485358401)) (.lf 546275932 675447661)) (.spT (.spC (.lf 403724396 486001979) (.lf 403724396 486001979)) (.lf 553251951 676649610))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_78 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 392087964 491966308) (.lf 392087964 491966308)) (.lf 464696847 588173077)) (.spT (.spC (.lf 393476911 487312803) (.lf 393476911 487312803)) (.lf 540460166 678117152))) (.spC (.spT (.spC (.lf 396788261 485358401) (.lf 396788261 485358401)) (.lf 546275932 675447661)) (.spT (.spC (.lf 403724396 486001979) (.lf 403724396 486001979)) (.lf 553251951 676649610)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B4_sub_78_p0 c4_B4_sub_78_p1)

private theorem c4_B4_sub_79_p0 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.lf 751058297 967978773) (.spT (.lf 682640664 868682955) (.lf 753258663 964311496))) (.lf 1017562854 1350430118)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_79_p1 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 690902953 865609453) (.lf 761555031 960803832)) (.spT (.lf 699641317 865062074) (.lf 772018005 960056476))) (.lf 1041647182 1332073327)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_79 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 751058297 967978773) (.spT (.lf 682640664 868682955) (.lf 753258663 964311496))) (.lf 1017562854 1350430118)) (.spT (.spC (.spT (.lf 690902953 865609453) (.lf 761555031 960803832)) (.spT (.lf 699641317 865062074) (.lf 772018005 960056476))) (.lf 1041647182 1332073327))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B4_sub_79_p0 c4_B4_sub_79_p1)

theorem c4_B4_sub_80 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1272795521 1728473902) (.lf 1392460057 1913410004)) (.spT (.lf 1302920858 1704984078) (.lf 1425417691 1885945308))) (.spC (.lf 1853617260 2606419172) (.lf 1853617260 2606419172))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_bot_s1_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B4_sub_82_p0 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 18433296 18433296) (.lf 19083177 22236362)) (.spT (.lf 18409210 18409210) (.lf 19064595 22217780))) (.lf 29200515 34047926)) (.spT (.spT (.lf 18373340 18373340) (.lf 19008860 22138047)) (.lf 29172012 33995059))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_82_p1 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18325990 18325990) (.lf 19008814 22122922)) (.spT (.lf 18279178 18279178) (.lf 18962497 22058077))) (.lf 29115077 33901211)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_82_p2 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18232895 18232895) (.lf 18934706 22013066)) (.spT (.lf 18187135 18187135) (.lf 18906983 21957620))) (.lf 29044030 33781095)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_82_p3 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18141890 18141890) (.lf 18868448 21903197)) (.spT (.lf 18097153 18097153) (.lf 18831739 21848134))) (.lf 28987359 33675979)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_82_p4 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18052917 18052917) (.lf 18796719 21799691)) (.spT (.lf 18009176 18009176) (.lf 18769131 21753711))) (.lf 28996137 33658950)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_82_p5 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17965921 17965921) (.lf 18731118 21695259)) (.spT (.lf 16146559 18654058) (.lf 18703707 21649573))) (.lf 28953703 33557073)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_82_p6 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16115050 18608794) (.lf 18667207 21598464)) (.spT (.lf 16099312 18575255) (.lf 18648977 21562005))) (.lf 28883091 33449579)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_82_p7 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16067899 18536287) (.lf 18612589 21517210)) (.spT (.lf 16052193 18484619) (.lf 18594395 21462627))) (.lf 28826734 33345201)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_82_p8 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16020377 18440528) (.lf 18557541 21412635)) (.spT (.lf 15989026 18400950) (.lf 18521225 21367239))) (.lf 28815853 33262578)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_82_p9 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15900478 18358532) (.lf 18502374 21321802)) (.spT (.lf 15877175 18326719) (.lf 18475258 21285647))) (.lf 28759627 33204772)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_82_p10 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15853108 18279120) (.lf 18447253 21233563)) (.spT (.lf 15829908 18175495) (.lf 18420257 21197568))) (.lf 28749638 33158587)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_82_p11 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15813445 18139666) (.lf 18401099 21158596)) (.spT (.lf 15782619 18091746) (.lf 18365230 21104792))) (.lf 28721562 33072109)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_82_p12 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15758408 18063518) (.lf 18337056 21071941)) (.spT (.lf 15743064 18012882) (.lf 18319201 21018376))) (.lf 28711513 32980220)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_82_p13 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15712345 17985761) (.lf 18283456 20985390)) (.spT (.lf 15697031 17953044) (.lf 18265636 20949750))) (.lf 28701339 32888254)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_82_p14 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15674082 17906423) (.lf 18238932 20898748)) (.spT (.lf 15587614 17873754) (.lf 18221138 20863160))) (.lf 28659378 32810901)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_82_p15 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15564792 17836039) (.lf 18194460 20821068)) (.spT (.lf 15549592 17812302) (.lf 18176692 20794416))) (.lf 28617417 32733548)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_82 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18433296 18433296) (.lf 19083177 22236362)) (.spT (.lf 18409210 18409210) (.lf 19064595 22217780))) (.lf 29200515 34047926)) (.spT (.spT (.lf 18373340 18373340) (.lf 19008860 22138047)) (.lf 29172012 33995059))) (.spT (.spC (.spT (.lf 18325990 18325990) (.lf 19008814 22122922)) (.spT (.lf 18279178 18279178) (.lf 18962497 22058077))) (.lf 29115077 33901211))) (.spC (.spT (.spC (.spT (.lf 18232895 18232895) (.lf 18934706 22013066)) (.spT (.lf 18187135 18187135) (.lf 18906983 21957620))) (.lf 29044030 33781095)) (.spT (.spC (.spT (.lf 18141890 18141890) (.lf 18868448 21903197)) (.spT (.lf 18097153 18097153) (.lf 18831739 21848134))) (.lf 28987359 33675979)))) (.spC (.spC (.spT (.spC (.spT (.lf 18052917 18052917) (.lf 18796719 21799691)) (.spT (.lf 18009176 18009176) (.lf 18769131 21753711))) (.lf 28996137 33658950)) (.spT (.spC (.spT (.lf 17965921 17965921) (.lf 18731118 21695259)) (.spT (.lf 16146559 18654058) (.lf 18703707 21649573))) (.lf 28953703 33557073))) (.spC (.spT (.spC (.spT (.lf 16115050 18608794) (.lf 18667207 21598464)) (.spT (.lf 16099312 18575255) (.lf 18648977 21562005))) (.lf 28883091 33449579)) (.spT (.spC (.spT (.lf 16067899 18536287) (.lf 18612589 21517210)) (.spT (.lf 16052193 18484619) (.lf 18594395 21462627))) (.lf 28826734 33345201))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16020377 18440528) (.lf 18557541 21412635)) (.spT (.lf 15989026 18400950) (.lf 18521225 21367239))) (.lf 28815853 33262578)) (.spT (.spC (.spT (.lf 15900478 18358532) (.lf 18502374 21321802)) (.spT (.lf 15877175 18326719) (.lf 18475258 21285647))) (.lf 28759627 33204772))) (.spC (.spT (.spC (.spT (.lf 15853108 18279120) (.lf 18447253 21233563)) (.spT (.lf 15829908 18175495) (.lf 18420257 21197568))) (.lf 28749638 33158587)) (.spT (.spC (.spT (.lf 15813445 18139666) (.lf 18401099 21158596)) (.spT (.lf 15782619 18091746) (.lf 18365230 21104792))) (.lf 28721562 33072109)))) (.spC (.spC (.spT (.spC (.spT (.lf 15758408 18063518) (.lf 18337056 21071941)) (.spT (.lf 15743064 18012882) (.lf 18319201 21018376))) (.lf 28711513 32980220)) (.spT (.spC (.spT (.lf 15712345 17985761) (.lf 18283456 20985390)) (.spT (.lf 15697031 17953044) (.lf 18265636 20949750))) (.lf 28701339 32888254))) (.spC (.spT (.spC (.spT (.lf 15674082 17906423) (.lf 18238932 20898748)) (.spT (.lf 15587614 17873754) (.lf 18221138 20863160))) (.lf 28659378 32810901)) (.spT (.spC (.spT (.lf 15564792 17836039) (.lf 18194460 20821068)) (.spT (.lf 15549592 17812302) (.lf 18176692 20794416))) (.lf 28617417 32733548)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) c4_B4_sub_82_p0 c4_B4_sub_82_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) c4_B4_sub_82_p2 c4_B4_sub_82_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) c4_B4_sub_82_p4 c4_B4_sub_82_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) c4_B4_sub_82_p6 c4_B4_sub_82_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) c4_B4_sub_82_p8 c4_B4_sub_82_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) c4_B4_sub_82_p10 c4_B4_sub_82_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) c4_B4_sub_82_p12 c4_B4_sub_82_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) c4_B4_sub_82_p14 c4_B4_sub_82_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 204675604 254223278) (.lf 242578493 301601890)) (.spT (.lf 204875580 252280917) (.lf 242815502 299705820))) (.spC (.spT (.lf 205375520 250861526) (.lf 243408024 298402156)) (.spT (.lf 205977795 250247169) (.lf 244121831 297450414)))) (.spC (.spC (.spT (.lf 206776347 249818013) (.lf 245068263 296725611)) (.spT (.lf 207787973 249228835) (.lf 246267228 296365921))) (.spC (.spT (.lf 208525262 248951118) (.lf 247714464 296365215)) (.spT (.lf 210339695 248891885) (.lf 249291491 296607834))))) = true) ∧
    (evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 392087964 491966308) (.lf 392087964 491966308)) (.lf 464696847 588173077)) (.spT (.spC (.lf 393476911 487312803) (.lf 393476911 487312803)) (.lf 540460166 678117152))) (.spC (.spT (.spC (.lf 396788261 485358401) (.lf 396788261 485358401)) (.lf 546275932 675447661)) (.spT (.spC (.lf 403724396 486001979) (.lf 403724396 486001979)) (.lf 553251951 676649610)))) = true) ∧
    (evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 751058297 967978773) (.spT (.lf 682640664 868682955) (.lf 753258663 964311496))) (.lf 1017562854 1350430118)) (.spT (.spC (.spT (.lf 690902953 865609453) (.lf 761555031 960803832)) (.spT (.lf 699641317 865062074) (.lf 772018005 960056476))) (.lf 1041647182 1332073327))) = true) ∧
    (evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1272795521 1728473902) (.lf 1392460057 1913410004)) (.spT (.lf 1302920858 1704984078) (.lf 1425417691 1885945308))) (.spC (.lf 1853617260 2606419172) (.lf 1853617260 2606419172))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18433296 18433296) (.lf 19083177 22236362)) (.spT (.lf 18409210 18409210) (.lf 19064595 22217780))) (.lf 29200515 34047926)) (.spT (.spT (.lf 18373340 18373340) (.lf 19008860 22138047)) (.lf 29172012 33995059))) (.spT (.spC (.spT (.lf 18325990 18325990) (.lf 19008814 22122922)) (.spT (.lf 18279178 18279178) (.lf 18962497 22058077))) (.lf 29115077 33901211))) (.spC (.spT (.spC (.spT (.lf 18232895 18232895) (.lf 18934706 22013066)) (.spT (.lf 18187135 18187135) (.lf 18906983 21957620))) (.lf 29044030 33781095)) (.spT (.spC (.spT (.lf 18141890 18141890) (.lf 18868448 21903197)) (.spT (.lf 18097153 18097153) (.lf 18831739 21848134))) (.lf 28987359 33675979)))) (.spC (.spC (.spT (.spC (.spT (.lf 18052917 18052917) (.lf 18796719 21799691)) (.spT (.lf 18009176 18009176) (.lf 18769131 21753711))) (.lf 28996137 33658950)) (.spT (.spC (.spT (.lf 17965921 17965921) (.lf 18731118 21695259)) (.spT (.lf 16146559 18654058) (.lf 18703707 21649573))) (.lf 28953703 33557073))) (.spC (.spT (.spC (.spT (.lf 16115050 18608794) (.lf 18667207 21598464)) (.spT (.lf 16099312 18575255) (.lf 18648977 21562005))) (.lf 28883091 33449579)) (.spT (.spC (.spT (.lf 16067899 18536287) (.lf 18612589 21517210)) (.spT (.lf 16052193 18484619) (.lf 18594395 21462627))) (.lf 28826734 33345201))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16020377 18440528) (.lf 18557541 21412635)) (.spT (.lf 15989026 18400950) (.lf 18521225 21367239))) (.lf 28815853 33262578)) (.spT (.spC (.spT (.lf 15900478 18358532) (.lf 18502374 21321802)) (.spT (.lf 15877175 18326719) (.lf 18475258 21285647))) (.lf 28759627 33204772))) (.spC (.spT (.spC (.spT (.lf 15853108 18279120) (.lf 18447253 21233563)) (.spT (.lf 15829908 18175495) (.lf 18420257 21197568))) (.lf 28749638 33158587)) (.spT (.spC (.spT (.lf 15813445 18139666) (.lf 18401099 21158596)) (.spT (.lf 15782619 18091746) (.lf 18365230 21104792))) (.lf 28721562 33072109)))) (.spC (.spC (.spT (.spC (.spT (.lf 15758408 18063518) (.lf 18337056 21071941)) (.spT (.lf 15743064 18012882) (.lf 18319201 21018376))) (.lf 28711513 32980220)) (.spT (.spC (.spT (.lf 15712345 17985761) (.lf 18283456 20985390)) (.spT (.lf 15697031 17953044) (.lf 18265636 20949750))) (.lf 28701339 32888254))) (.spC (.spT (.spC (.spT (.lf 15674082 17906423) (.lf 18238932 20898748)) (.spT (.lf 15587614 17873754) (.lf 18221138 20863160))) (.lf 28659378 32810901)) (.spT (.spC (.spT (.lf 15564792 17836039) (.lf 18194460 20821068)) (.spT (.lf 15549592 17812302) (.lf 18176692 20794416))) (.lf 28617417 32733548)))))) = true) :=
  ⟨c4_B4_sub_77, c4_B4_sub_78, c4_B4_sub_79, c4_B4_sub_80, c4_B4_bot_s1_2, c4_B4_sub_82⟩
