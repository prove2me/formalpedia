-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P06_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:34:45.882533+00:00
-- url     : https://prove2.me/submissions/4e07dd47-9052-4b27-ba71-d653776c4ad4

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

private theorem c4_B0d_sub_104_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩
      (.spC (.spT (.spC (.lf 388399643 430254851) (.lf 388399643 430254851)) (.lf 468758190 526517693)) (.spT (.spC (.lf 378670943 416585962) (.lf 378670943 416585962)) (.lf 457016656 509621496))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_104_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 547254196 624766310) (.lf 586180227 672851407)) (.spT (.lf 534576493 604379432) (.lf 572600762 651350588))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_104_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 371415835 406651413) (.lf 448260491 497103977)) (.spT (.lf 365657450 398609531) (.lf 441310716 487659729))) (.spC (.lf 557276353 628244439) (.spT (.lf 517221265 577356067) (.lf 554011062 622802287)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_104_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 361184928 392869166) (.lf 436854341 480240035)) (.spT (.lf 358802224 388595295) (.lf 433423808 474429448))) (.spC (.lf 545758297 609055576) (.spT (.lf 508023811 561219698) (.lf 544159396 605857773)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_104_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 355769499 385990525) (.lf 393421131 428252560)) (.spT (.lf 353172641 383430311) (.lf 390549444 426146656))) (.spC (.lf 539795251 598333904) (.lf 539004535 597016045))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_104 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 388399643 430254851) (.lf 388399643 430254851)) (.lf 468758190 526517693)) (.spT (.spC (.lf 378670943 416585962) (.lf 378670943 416585962)) (.lf 457016656 509621496))) (.spC (.spT (.lf 547254196 624766310) (.lf 586180227 672851407)) (.spT (.lf 534576493 604379432) (.lf 572600762 651350588)))) (.spT (.spC (.spT (.lf 371415835 406651413) (.lf 448260491 497103977)) (.spT (.lf 365657450 398609531) (.lf 441310716 487659729))) (.spC (.lf 557276353 628244439) (.spT (.lf 517221265 577356067) (.lf 554011062 622802287))))) (.spC (.spT (.spC (.spT (.lf 361184928 392869166) (.lf 436854341 480240035)) (.spT (.lf 358802224 388595295) (.lf 433423808 474429448))) (.spC (.lf 545758297 609055576) (.spT (.lf 508023811 561219698) (.lf 544159396 605857773)))) (.spT (.spC (.spT (.lf 355769499 385990525) (.lf 393421131 428252560)) (.spT (.lf 353172641 383430311) (.lf 390549444 426146656))) (.spC (.lf 539795251 598333904) (.lf 539004535 597016045))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩) (by decide +kernel) c4_B0d_sub_104_p0 c4_B0d_sub_104_p1) c4_B0d_sub_104_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B0d_sub_104_p3 c4_B0d_sub_104_p4))

private theorem c4_B0d_sub_105_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 730084879 856647914) (.lf 730084879 856647914)) (.spC (.lf 876101854 1057617515) (.lf 876101854 1057617515))) (.spT (.spC (.lf 703393604 812324877) (.lf 703393604 812324877)) (.lf 845891446 1001816688))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_105_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 1017143142 1261784650) (.lf 1154881276 1471570423)) (.spT (.lf 983792583 1194007708) (.lf 1051569525 1290538504))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_105_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 689392276 786493871) (.lf 689392276 786493871)) (.lf 829053642 969242255)) (.spT (.lf 684093116 772480329) (.lf 823268142 949210521))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_105_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 966085697 1152658616) (.lf 1032642749 1245435113)) (.spT (.lf 958582119 1129313715) (.lf 1024622223 1219368403))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_105 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 730084879 856647914) (.lf 730084879 856647914)) (.spC (.lf 876101854 1057617515) (.lf 876101854 1057617515))) (.spT (.spC (.lf 703393604 812324877) (.lf 703393604 812324877)) (.lf 845891446 1001816688))) (.spC (.spT (.lf 1017143142 1261784650) (.lf 1154881276 1471570423)) (.spT (.lf 983792583 1194007708) (.lf 1051569525 1290538504)))) (.spT (.spC (.spT (.spC (.lf 689392276 786493871) (.lf 689392276 786493871)) (.lf 829053642 969242255)) (.spT (.lf 684093116 772480329) (.lf 823268142 949210521))) (.spC (.spT (.lf 966085697 1152658616) (.lf 1032642749 1245435113)) (.spT (.lf 958582119 1129313715) (.lf 1024622223 1219368403))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0d_sub_105_p0 c4_B0d_sub_105_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0d_sub_105_p2 c4_B0d_sub_105_p3))

private theorem c4_B0d_sub_106_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.spT (.lf 1287686063 1685611794) (.lf 1351014886 1796437234)) (.lf 1309524985 1687526245)) (.spC (.lf 1565977784 2160227419) (.lf 1550685032 2095997861))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_106_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.lf 1282069598 1603109037) (.lf 1282069598 1603109037)) (.spC (.lf 1523142514 1975676270) (.lf 1523142514 1975676270))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_106_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.spC (.lf 1830947725 2712992533) (.lf 1799319069 2604049386)) (.spC (.spT (.lf 1996558240 3082996689) (.lf 2110933938 3347866727)) (.lf 1991768561 2959495229))) (.spT (.spC (.lf 1751232748 2372752610) (.lf 1751232748 2372752610)) (.lf 1953854719 2763523554))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_106 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.spT (.lf 1287686063 1685611794) (.lf 1351014886 1796437234)) (.lf 1309524985 1687526245)) (.spC (.lf 1565977784 2160227419) (.lf 1550685032 2095997861))) (.spT (.spC (.lf 1282069598 1603109037) (.lf 1282069598 1603109037)) (.spC (.lf 1523142514 1975676270) (.lf 1523142514 1975676270)))) (.spC (.spT (.spC (.lf 1830947725 2712992533) (.lf 1799319069 2604049386)) (.spC (.spT (.lf 1996558240 3082996689) (.lf 2110933938 3347866727)) (.lf 1991768561 2959495229))) (.spT (.spC (.lf 1751232748 2372752610) (.lf 1751232748 2372752610)) (.lf 1953854719 2763523554)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B0d_sub_106_p0 c4_B0d_sub_106_p1) c4_B0d_sub_106_p2)

theorem c4_B0d_bot_s1_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0d_sub_108_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217608622042866154796818104320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15376620 15376620) (.lf 16288150 16934248)) (.spT (.lf 15357244 15357244) (.lf 16272228 16910365))) (.lf 21609954 21609954)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_108_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217608622042866154796818104320, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15337943 15337943) (.lf 16248577 16892632)) (.spT (.lf 15318716 15318716) (.lf 16224741 16876741))) (.lf 21570627 21570627)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_108_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26604379 26604379) (.lf 28472791 29665475)) (.spT (.lf 26564473 26564473) (.lf 28444903 29609701))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_108_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15299562 15299562) (.lf 16207161 16851200)) (.spT (.lf 15280482 15280482) (.lf 16191357 16835396))) (.lf 21531635 21531635)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_108_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15261475 15261475) (.lf 16172661 16814493)) (.spT (.lf 15242540 15242540) (.lf 16156868 16798699))) (.lf 21492974 21492974)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_108_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26524933 26524933) (.lf 28403358 29581438)) (.spT (.lf 26485755 26485755) (.lf 28361650 29525826))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_108_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217763364547776827331180494848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15223677 15223677) (.lf 16136137 16773404)) (.spT (.lf 15204886 15204886) (.lf 16128270 16757670))) (.lf 21454641 21454641)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_108_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217763364547776827331180494848, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15186167 15186167) (.lf 16096923 16734377)) (.spT (.lf 15167518 15167518) (.lf 16081218 16718672))) (.lf 21416631 21416631)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_108_p8 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26446935 26446935) (.lf 28334081 29497491)) (.spT (.lf 26408468 26408468) (.lf 28292515 29455925))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_108_p9 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217840735800232163598361690112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15148940 15148940) (.lf 16062440 16694770)) (.spT (.lf 15130431 15130431) (.lf 16054594 16686923))) (.lf 21378941 21378941)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_108_p10 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217840735800232163598361690112, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15111993 15111993) (.lf 16034209 16662483)) (.spT (.lf 15093624 15093624) (.lf 16010755 16639030))) (.lf 21341568 21341568)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_108_p11 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26370352 26370352) (.lf 28265007 29416375)) (.spT (.lf 26332582 26332582) (.lf 28223563 29374931))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_108 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15376620 15376620) (.lf 16288150 16934248)) (.spT (.lf 15357244 15357244) (.lf 16272228 16910365))) (.lf 21609954 21609954)) (.spT (.spC (.spT (.lf 15337943 15337943) (.lf 16248577 16892632)) (.spT (.lf 15318716 15318716) (.lf 16224741 16876741))) (.lf 21570627 21570627))) (.spC (.spT (.lf 26604379 26604379) (.lf 28472791 29665475)) (.spT (.lf 26564473 26564473) (.lf 28444903 29609701)))) (.spT (.spC (.spT (.spC (.spT (.lf 15299562 15299562) (.lf 16207161 16851200)) (.spT (.lf 15280482 15280482) (.lf 16191357 16835396))) (.lf 21531635 21531635)) (.spT (.spC (.spT (.lf 15261475 15261475) (.lf 16172661 16814493)) (.spT (.lf 15242540 15242540) (.lf 16156868 16798699))) (.lf 21492974 21492974))) (.spC (.spT (.lf 26524933 26524933) (.lf 28403358 29581438)) (.spT (.lf 26485755 26485755) (.lf 28361650 29525826))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15223677 15223677) (.lf 16136137 16773404)) (.spT (.lf 15204886 15204886) (.lf 16128270 16757670))) (.lf 21454641 21454641)) (.spT (.spC (.spT (.lf 15186167 15186167) (.lf 16096923 16734377)) (.spT (.lf 15167518 15167518) (.lf 16081218 16718672))) (.lf 21416631 21416631))) (.spC (.spT (.lf 26446935 26446935) (.lf 28334081 29497491)) (.spT (.lf 26408468 26408468) (.lf 28292515 29455925)))) (.spT (.spC (.spT (.spC (.spT (.lf 15148940 15148940) (.lf 16062440 16694770)) (.spT (.lf 15130431 15130431) (.lf 16054594 16686923))) (.lf 21378941 21378941)) (.spT (.spC (.spT (.lf 15111993 15111993) (.lf 16034209 16662483)) (.spT (.lf 15093624 15093624) (.lf 16010755 16639030))) (.lf 21341568 21341568))) (.spC (.spT (.lf 26370352 26370352) (.lf 28265007 29416375)) (.spT (.lf 26332582 26332582) (.lf 28223563 29374931)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217608622042866154796818104320, 0, true⟩) (by decide +kernel) c4_B0d_sub_108_p0 c4_B0d_sub_108_p1) c4_B0d_sub_108_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩) (by decide +kernel) c4_B0d_sub_108_p3 c4_B0d_sub_108_p4) c4_B0d_sub_108_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217763364547776827331180494848, 0, true⟩) (by decide +kernel) c4_B0d_sub_108_p6 c4_B0d_sub_108_p7) c4_B0d_sub_108_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217840735800232163598361690112, 0, true⟩) (by decide +kernel) c4_B0d_sub_108_p9 c4_B0d_sub_108_p10) c4_B0d_sub_108_p11)))

private theorem c4_B0d_sub_109_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217918107052687499865542885376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15075324 15075324) (.lf 15995228 16621785)) (.spT (.lf 15057092 15057092) (.lf 15979623 16606180))) (.lf 21304508 21304508)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_109_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217918107052687499865542885376, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15038929 15038929) (.lf 15964079 16581865)) (.spT (.lf 15020833 15020833) (.lf 15948504 16566290))) (.lf 21267758 21267758)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_109_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26295154 26295154) (.lf 28182613 29335430)) (.spT (.lf 26258066 26258066) (.lf 28155077 29294126))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_109_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423217995478305142836132724080640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15002806 15002806) (.lf 15925096 16542476)) (.spT (.lf 14984845 14984845) (.lf 15909545 16534700))) (.lf 21231314 21231314)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_109_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217995478305142836132724080640, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14966951 14966951) (.lf 15894069 16508116)) (.spT (.lf 14949123 14949123) (.lf 15870798 16484845))) (.lf 21195174 21195174)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_109_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26221312 26221312) (.lf 28113854 29252291)) (.spT (.lf 26184890 26184890) (.lf 28086399 29224836))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_109_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218072849557598172399905275904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14931362 14931362) (.lf 15855329 16470128)) (.spT (.lf 14913666 14913666) (.lf 15839845 16454644))) (.lf 21159334 21159334)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_109_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218072849557598172399905275904, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14896036 14896036) (.lf 15819588 16430481)) (.spT (.lf 14878470 14878470) (.lf 15804170 16415062))) (.lf 21123790 21123790)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_109_p8 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26148796 26148796) (.lf 28059024 29183097)) (.spT (.lf 26113027 26113027) (.lf 28017962 29142035))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_109_p9 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218150220810053508667086471168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14860970 14860970) (.lf 15781034 16398414)) (.spT (.lf 14843533 14843533) (.lf 15773336 16383018))) (.lf 21088541 21088541)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_109_p10 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218150220810053508667086471168, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14826161 14826161) (.lf 15750212 16367770)) (.spT (.lf 14808852 14808852) (.lf 15734846 16344721))) (.lf 21053582 21053582)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_109_p11 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26077579 26077579) (.lf 27976934 29105255)) (.spT (.lf 26042449 26042449) (.lf 27949626 29064293))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_109 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15075324 15075324) (.lf 15995228 16621785)) (.spT (.lf 15057092 15057092) (.lf 15979623 16606180))) (.lf 21304508 21304508)) (.spT (.spC (.spT (.lf 15038929 15038929) (.lf 15964079 16581865)) (.spT (.lf 15020833 15020833) (.lf 15948504 16566290))) (.lf 21267758 21267758))) (.spC (.spT (.lf 26295154 26295154) (.lf 28182613 29335430)) (.spT (.lf 26258066 26258066) (.lf 28155077 29294126)))) (.spT (.spC (.spT (.spC (.spT (.lf 15002806 15002806) (.lf 15925096 16542476)) (.spT (.lf 14984845 14984845) (.lf 15909545 16534700))) (.lf 21231314 21231314)) (.spT (.spC (.spT (.lf 14966951 14966951) (.lf 15894069 16508116)) (.spT (.lf 14949123 14949123) (.lf 15870798 16484845))) (.lf 21195174 21195174))) (.spC (.spT (.lf 26221312 26221312) (.lf 28113854 29252291)) (.spT (.lf 26184890 26184890) (.lf 28086399 29224836))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14931362 14931362) (.lf 15855329 16470128)) (.spT (.lf 14913666 14913666) (.lf 15839845 16454644))) (.lf 21159334 21159334)) (.spT (.spC (.spT (.lf 14896036 14896036) (.lf 15819588 16430481)) (.spT (.lf 14878470 14878470) (.lf 15804170 16415062))) (.lf 21123790 21123790))) (.spC (.spT (.lf 26148796 26148796) (.lf 28059024 29183097)) (.spT (.lf 26113027 26113027) (.lf 28017962 29142035)))) (.spT (.spC (.spT (.spC (.spT (.lf 14860970 14860970) (.lf 15781034 16398414)) (.spT (.lf 14843533 14843533) (.lf 15773336 16383018))) (.lf 21088541 21088541)) (.spT (.spC (.spT (.lf 14826161 14826161) (.lf 15750212 16367770)) (.spT (.lf 14808852 14808852) (.lf 15734846 16344721))) (.lf 21053582 21053582))) (.spC (.spT (.lf 26077579 26077579) (.lf 27976934 29105255)) (.spT (.lf 26042449 26042449) (.lf 27949626 29064293)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217918107052687499865542885376, 0, true⟩) (by decide +kernel) c4_B0d_sub_109_p0 c4_B0d_sub_109_p1) c4_B0d_sub_109_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217995478305142836132724080640, 0, true⟩) (by decide +kernel) c4_B0d_sub_109_p3 c4_B0d_sub_109_p4) c4_B0d_sub_109_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218072849557598172399905275904, 0, true⟩) (by decide +kernel) c4_B0d_sub_109_p6 c4_B0d_sub_109_p7) c4_B0d_sub_109_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218150220810053508667086471168, 0, true⟩) (by decide +kernel) c4_B0d_sub_109_p9 c4_B0d_sub_109_p10) c4_B0d_sub_109_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 388399643 430254851) (.lf 388399643 430254851)) (.lf 468758190 526517693)) (.spT (.spC (.lf 378670943 416585962) (.lf 378670943 416585962)) (.lf 457016656 509621496))) (.spC (.spT (.lf 547254196 624766310) (.lf 586180227 672851407)) (.spT (.lf 534576493 604379432) (.lf 572600762 651350588)))) (.spT (.spC (.spT (.lf 371415835 406651413) (.lf 448260491 497103977)) (.spT (.lf 365657450 398609531) (.lf 441310716 487659729))) (.spC (.lf 557276353 628244439) (.spT (.lf 517221265 577356067) (.lf 554011062 622802287))))) (.spC (.spT (.spC (.spT (.lf 361184928 392869166) (.lf 436854341 480240035)) (.spT (.lf 358802224 388595295) (.lf 433423808 474429448))) (.spC (.lf 545758297 609055576) (.spT (.lf 508023811 561219698) (.lf 544159396 605857773)))) (.spT (.spC (.spT (.lf 355769499 385990525) (.lf 393421131 428252560)) (.spT (.lf 353172641 383430311) (.lf 390549444 426146656))) (.spC (.lf 539795251 598333904) (.lf 539004535 597016045))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 730084879 856647914) (.lf 730084879 856647914)) (.spC (.lf 876101854 1057617515) (.lf 876101854 1057617515))) (.spT (.spC (.lf 703393604 812324877) (.lf 703393604 812324877)) (.lf 845891446 1001816688))) (.spC (.spT (.lf 1017143142 1261784650) (.lf 1154881276 1471570423)) (.spT (.lf 983792583 1194007708) (.lf 1051569525 1290538504)))) (.spT (.spC (.spT (.spC (.lf 689392276 786493871) (.lf 689392276 786493871)) (.lf 829053642 969242255)) (.spT (.lf 684093116 772480329) (.lf 823268142 949210521))) (.spC (.spT (.lf 966085697 1152658616) (.lf 1032642749 1245435113)) (.spT (.lf 958582119 1129313715) (.lf 1024622223 1219368403))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.spT (.lf 1287686063 1685611794) (.lf 1351014886 1796437234)) (.lf 1309524985 1687526245)) (.spC (.lf 1565977784 2160227419) (.lf 1550685032 2095997861))) (.spT (.spC (.lf 1282069598 1603109037) (.lf 1282069598 1603109037)) (.spC (.lf 1523142514 1975676270) (.lf 1523142514 1975676270)))) (.spC (.spT (.spC (.lf 1830947725 2712992533) (.lf 1799319069 2604049386)) (.spC (.spT (.lf 1996558240 3082996689) (.lf 2110933938 3347866727)) (.lf 1991768561 2959495229))) (.spT (.spC (.lf 1751232748 2372752610) (.lf 1751232748 2372752610)) (.lf 1953854719 2763523554)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15376620 15376620) (.lf 16288150 16934248)) (.spT (.lf 15357244 15357244) (.lf 16272228 16910365))) (.lf 21609954 21609954)) (.spT (.spC (.spT (.lf 15337943 15337943) (.lf 16248577 16892632)) (.spT (.lf 15318716 15318716) (.lf 16224741 16876741))) (.lf 21570627 21570627))) (.spC (.spT (.lf 26604379 26604379) (.lf 28472791 29665475)) (.spT (.lf 26564473 26564473) (.lf 28444903 29609701)))) (.spT (.spC (.spT (.spC (.spT (.lf 15299562 15299562) (.lf 16207161 16851200)) (.spT (.lf 15280482 15280482) (.lf 16191357 16835396))) (.lf 21531635 21531635)) (.spT (.spC (.spT (.lf 15261475 15261475) (.lf 16172661 16814493)) (.spT (.lf 15242540 15242540) (.lf 16156868 16798699))) (.lf 21492974 21492974))) (.spC (.spT (.lf 26524933 26524933) (.lf 28403358 29581438)) (.spT (.lf 26485755 26485755) (.lf 28361650 29525826))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15223677 15223677) (.lf 16136137 16773404)) (.spT (.lf 15204886 15204886) (.lf 16128270 16757670))) (.lf 21454641 21454641)) (.spT (.spC (.spT (.lf 15186167 15186167) (.lf 16096923 16734377)) (.spT (.lf 15167518 15167518) (.lf 16081218 16718672))) (.lf 21416631 21416631))) (.spC (.spT (.lf 26446935 26446935) (.lf 28334081 29497491)) (.spT (.lf 26408468 26408468) (.lf 28292515 29455925)))) (.spT (.spC (.spT (.spC (.spT (.lf 15148940 15148940) (.lf 16062440 16694770)) (.spT (.lf 15130431 15130431) (.lf 16054594 16686923))) (.lf 21378941 21378941)) (.spT (.spC (.spT (.lf 15111993 15111993) (.lf 16034209 16662483)) (.spT (.lf 15093624 15093624) (.lf 16010755 16639030))) (.lf 21341568 21341568))) (.spC (.spT (.lf 26370352 26370352) (.lf 28265007 29416375)) (.spT (.lf 26332582 26332582) (.lf 28223563 29374931)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15075324 15075324) (.lf 15995228 16621785)) (.spT (.lf 15057092 15057092) (.lf 15979623 16606180))) (.lf 21304508 21304508)) (.spT (.spC (.spT (.lf 15038929 15038929) (.lf 15964079 16581865)) (.spT (.lf 15020833 15020833) (.lf 15948504 16566290))) (.lf 21267758 21267758))) (.spC (.spT (.lf 26295154 26295154) (.lf 28182613 29335430)) (.spT (.lf 26258066 26258066) (.lf 28155077 29294126)))) (.spT (.spC (.spT (.spC (.spT (.lf 15002806 15002806) (.lf 15925096 16542476)) (.spT (.lf 14984845 14984845) (.lf 15909545 16534700))) (.lf 21231314 21231314)) (.spT (.spC (.spT (.lf 14966951 14966951) (.lf 15894069 16508116)) (.spT (.lf 14949123 14949123) (.lf 15870798 16484845))) (.lf 21195174 21195174))) (.spC (.spT (.lf 26221312 26221312) (.lf 28113854 29252291)) (.spT (.lf 26184890 26184890) (.lf 28086399 29224836))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14931362 14931362) (.lf 15855329 16470128)) (.spT (.lf 14913666 14913666) (.lf 15839845 16454644))) (.lf 21159334 21159334)) (.spT (.spC (.spT (.lf 14896036 14896036) (.lf 15819588 16430481)) (.spT (.lf 14878470 14878470) (.lf 15804170 16415062))) (.lf 21123790 21123790))) (.spC (.spT (.lf 26148796 26148796) (.lf 28059024 29183097)) (.spT (.lf 26113027 26113027) (.lf 28017962 29142035)))) (.spT (.spC (.spT (.spC (.spT (.lf 14860970 14860970) (.lf 15781034 16398414)) (.spT (.lf 14843533 14843533) (.lf 15773336 16383018))) (.lf 21088541 21088541)) (.spT (.spC (.spT (.lf 14826161 14826161) (.lf 15750212 16367770)) (.spT (.lf 14808852 14808852) (.lf 15734846 16344721))) (.lf 21053582 21053582))) (.spC (.spT (.lf 26077579 26077579) (.lf 27976934 29105255)) (.spT (.lf 26042449 26042449) (.lf 27949626 29064293)))))) = true) :=
  ⟨c4_B0d_sub_104, c4_B0d_sub_105, c4_B0d_sub_106, c4_B0d_bot_s1_1, c4_B0d_sub_108, c4_B0d_sub_109⟩
