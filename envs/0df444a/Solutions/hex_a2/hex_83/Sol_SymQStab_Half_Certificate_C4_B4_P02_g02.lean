-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P02_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:49:45.302661+00:00
-- url     : https://prove2.me/submissions/260767ba-87eb-44cb-97fa-5bd4ddca7deb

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

private theorem c4_B4_sub_49_p0 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 201758359 263689320) (.lf 201758359 263689320)) (.lf 238568776 314012421)) (.spT (.spC (.lf 204660486 265899853) (.lf 204660486 265899853)) (.lf 242560576 317064975))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_49_p1 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 208088772 268146868) (.lf 246623730 320169061)) (.spT (.lf 211365760 271461784) (.lf 250507568 323324679))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_49_p2 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 214597358 273880811) (.lf 254337609 326536644)) (.spT (.lf 217869625 276330613) (.lf 258215851 329789363))) (.spC (.spT (.lf 220875486 278650183) (.lf 261778353 332846482)) (.spT (.lf 224136443 280941911) (.lf 265643191 335938353)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_49 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 201758359 263689320) (.lf 201758359 263689320)) (.lf 238568776 314012421)) (.spT (.spC (.lf 204660486 265899853) (.lf 204660486 265899853)) (.lf 242560576 317064975))) (.spC (.spT (.lf 208088772 268146868) (.lf 246623730 320169061)) (.spT (.lf 211365760 271461784) (.lf 250507568 323324679)))) (.spC (.spC (.spT (.lf 214597358 273880811) (.lf 254337609 326536644)) (.spT (.lf 217869625 276330613) (.lf 258215851 329789363))) (.spC (.spT (.lf 220875486 278650183) (.lf 261778353 332846482)) (.spT (.lf 224136443 280941911) (.lf 265643191 335938353))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B4_sub_49_p0 c4_B4_sub_49_p1) c4_B4_sub_49_p2)

private theorem c4_B4_sub_50_p0 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 388159691 521163366) (.lf 388159691 521163366)) (.lf 460041115 625391432)) (.spT (.spC (.lf 402435942 533369275) (.lf 402435942 533369275)) (.lf 476961117 639567649))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_50_p1 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 415130412 544020075) (.lf 415130412 544020075)) (.lf 493147961 653822551)) (.spT (.spC (.lf 428309156 555226594) (.lf 428309156 555226594)) (.lf 508803452 667521105))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_50 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 388159691 521163366) (.lf 388159691 521163366)) (.lf 460041115 625391432)) (.spT (.spC (.lf 402435942 533369275) (.lf 402435942 533369275)) (.lf 476961117 639567649))) (.spC (.spT (.spC (.lf 415130412 544020075) (.lf 415130412 544020075)) (.lf 493147961 653822551)) (.spT (.spC (.lf 428309156 555226594) (.lf 428309156 555226594)) (.lf 508803452 667521105)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B4_sub_50_p0 c4_B4_sub_50_p1)

theorem c4_B4_sub_51 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 738352767 1051222898) (.lf 753060989 1065931121)) (.spC (.lf 1020276179 1506662667) (.lf 1020276179 1506662667))) (.spT (.spC (.lf 802699312 1109907331) (.lf 802699312 1109907331)) (.lf 951347333 1340311763))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_52 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1269481250 1962155390) (.lf 1388834188 2190010999)) (.lf 1436531524 2233499746)) (.spC (.lf 1893609736 3173774926) (.lf 1893609736 3173774926))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_bot_s1_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B4_sub_54_p0 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 18699904 18699904) (.lf 19220678 23701108)) (.spT (.lf 18648816 18648816) (.lf 19173799 23654228))) (.lf 30147025 37219714)) (.spT (.spT (.lf 16336639 20144157) (.lf 19009907 23634258)) (.lf 29955005 36979596))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_54_p1 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16330477 20177064) (.lf 18959647 23398723)) (.spT (.lf 16229613 20060078) (.lf 18885368 23324444))) (.lf 29759032 36818661)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_54_p2 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16117197 19932439) (.lf 18797277 23236648)) (.spT (.lf 16018095 19799188) (.lf 18724349 23163720))) (.lf 29513138 36549936)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_54_p3 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15973840 19799249) (.lf 18587741 22994018)) (.spT (.lf 15839299 19594645) (.lf 18515345 22921621))) (.lf 29297818 36324986)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_54_p4 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15777342 19538506) (.lf 18442921 22852469)) (.spT (.lf 15644308 19336227) (.lf 18371298 22780846))) (.lf 29077488 36044121)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_54_p5 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15545308 19286724) (.lf 18255041 22638236)) (.spT (.lf 15525381 19252771) (.lf 18148390 22513810))) (.lf 28865347 35822522)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_54_p6 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15442309 19158428) (.lf 18051284 22402018)) (.spT (.lf 15311867 18960222) (.lf 17980908 22331643))) (.lf 28661971 35651426)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_54_p7 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15244666 18891275) (.lf 17901993 22247898)) (.spT (.lf 15185087 18834429) (.lf 17832029 22177934))) (.lf 28403898 35317617)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_54_p8 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15070828 18755333) (.lf 17697853 22004548)) (.spT (.lf 15048719 18691069) (.lf 17671891 22004548))) (.lf 28107466 34963830)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_54_p9 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14939262 18548503) (.lf 17543353 21837882)) (.spT (.lf 14765978 18385483) (.lf 17500418 21803534))) (.lf 27889367 34713781)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_54_p10 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14815657 18420808) (.lf 17398203 21682971)) (.spT (.lf 14735847 18327619) (.lf 17304481 21572209))) (.lf 27672161 34475631)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_54_p11 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14651696 18226676) (.lf 17205661 21452737)) (.spT (.lf 14587559 18157112) (.lf 17130345 21369052))) (.lf 27544360 34414709)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_54_p12 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14517619 18075709) (.lf 17048213 21272249)) (.spT (.lf 14415726 17983772) (.lf 17006571 21238936))) (.lf 27446312 34346045)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_54_p13 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14408809 18037231) (.lf 16920436 21143717)) (.spT (.lf 14293834 17858413) (.lf 16862772 21086053))) (.lf 27200199 34005777)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_54_p14 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14231258 17788460) (.lf 16788950 21001970)) (.spT (.lf 14182805 17742240) (.lf 16731789 20944809))) (.lf 27047900 33905983)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_54_p15 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14093064 17631639) (.lf 16625919 20813944)) (.spT (.lf 13963174 17469277) (.lf 16625919 20846417))) (.lf 26889879 33739987)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_54 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18699904 18699904) (.lf 19220678 23701108)) (.spT (.lf 18648816 18648816) (.lf 19173799 23654228))) (.lf 30147025 37219714)) (.spT (.spT (.lf 16336639 20144157) (.lf 19009907 23634258)) (.lf 29955005 36979596))) (.spT (.spC (.spT (.lf 16330477 20177064) (.lf 18959647 23398723)) (.spT (.lf 16229613 20060078) (.lf 18885368 23324444))) (.lf 29759032 36818661))) (.spC (.spT (.spC (.spT (.lf 16117197 19932439) (.lf 18797277 23236648)) (.spT (.lf 16018095 19799188) (.lf 18724349 23163720))) (.lf 29513138 36549936)) (.spT (.spC (.spT (.lf 15973840 19799249) (.lf 18587741 22994018)) (.spT (.lf 15839299 19594645) (.lf 18515345 22921621))) (.lf 29297818 36324986)))) (.spC (.spC (.spT (.spC (.spT (.lf 15777342 19538506) (.lf 18442921 22852469)) (.spT (.lf 15644308 19336227) (.lf 18371298 22780846))) (.lf 29077488 36044121)) (.spT (.spC (.spT (.lf 15545308 19286724) (.lf 18255041 22638236)) (.spT (.lf 15525381 19252771) (.lf 18148390 22513810))) (.lf 28865347 35822522))) (.spC (.spT (.spC (.spT (.lf 15442309 19158428) (.lf 18051284 22402018)) (.spT (.lf 15311867 18960222) (.lf 17980908 22331643))) (.lf 28661971 35651426)) (.spT (.spC (.spT (.lf 15244666 18891275) (.lf 17901993 22247898)) (.spT (.lf 15185087 18834429) (.lf 17832029 22177934))) (.lf 28403898 35317617))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15070828 18755333) (.lf 17697853 22004548)) (.spT (.lf 15048719 18691069) (.lf 17671891 22004548))) (.lf 28107466 34963830)) (.spT (.spC (.spT (.lf 14939262 18548503) (.lf 17543353 21837882)) (.spT (.lf 14765978 18385483) (.lf 17500418 21803534))) (.lf 27889367 34713781))) (.spC (.spT (.spC (.spT (.lf 14815657 18420808) (.lf 17398203 21682971)) (.spT (.lf 14735847 18327619) (.lf 17304481 21572209))) (.lf 27672161 34475631)) (.spT (.spC (.spT (.lf 14651696 18226676) (.lf 17205661 21452737)) (.spT (.lf 14587559 18157112) (.lf 17130345 21369052))) (.lf 27544360 34414709)))) (.spC (.spC (.spT (.spC (.spT (.lf 14517619 18075709) (.lf 17048213 21272249)) (.spT (.lf 14415726 17983772) (.lf 17006571 21238936))) (.lf 27446312 34346045)) (.spT (.spC (.spT (.lf 14408809 18037231) (.lf 16920436 21143717)) (.spT (.lf 14293834 17858413) (.lf 16862772 21086053))) (.lf 27200199 34005777))) (.spC (.spT (.spC (.spT (.lf 14231258 17788460) (.lf 16788950 21001970)) (.spT (.lf 14182805 17742240) (.lf 16731789 20944809))) (.lf 27047900 33905983)) (.spT (.spC (.spT (.lf 14093064 17631639) (.lf 16625919 20813944)) (.spT (.lf 13963174 17469277) (.lf 16625919 20846417))) (.lf 26889879 33739987)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩) (by decide +kernel) c4_B4_sub_54_p0 c4_B4_sub_54_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩) (by decide +kernel) c4_B4_sub_54_p2 c4_B4_sub_54_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩) (by decide +kernel) c4_B4_sub_54_p4 c4_B4_sub_54_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩) (by decide +kernel) c4_B4_sub_54_p6 c4_B4_sub_54_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) c4_B4_sub_54_p8 c4_B4_sub_54_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) c4_B4_sub_54_p10 c4_B4_sub_54_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) c4_B4_sub_54_p12 c4_B4_sub_54_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) c4_B4_sub_54_p14 c4_B4_sub_54_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 201758359 263689320) (.lf 201758359 263689320)) (.lf 238568776 314012421)) (.spT (.spC (.lf 204660486 265899853) (.lf 204660486 265899853)) (.lf 242560576 317064975))) (.spC (.spT (.lf 208088772 268146868) (.lf 246623730 320169061)) (.spT (.lf 211365760 271461784) (.lf 250507568 323324679)))) (.spC (.spC (.spT (.lf 214597358 273880811) (.lf 254337609 326536644)) (.spT (.lf 217869625 276330613) (.lf 258215851 329789363))) (.spC (.spT (.lf 220875486 278650183) (.lf 261778353 332846482)) (.spT (.lf 224136443 280941911) (.lf 265643191 335938353))))) = true) ∧
    (evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 388159691 521163366) (.lf 388159691 521163366)) (.lf 460041115 625391432)) (.spT (.spC (.lf 402435942 533369275) (.lf 402435942 533369275)) (.lf 476961117 639567649))) (.spC (.spT (.spC (.lf 415130412 544020075) (.lf 415130412 544020075)) (.lf 493147961 653822551)) (.spT (.spC (.lf 428309156 555226594) (.lf 428309156 555226594)) (.lf 508803452 667521105)))) = true) ∧
    (evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 738352767 1051222898) (.lf 753060989 1065931121)) (.spC (.lf 1020276179 1506662667) (.lf 1020276179 1506662667))) (.spT (.spC (.lf 802699312 1109907331) (.lf 802699312 1109907331)) (.lf 951347333 1340311763))) = true) ∧
    (evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1269481250 1962155390) (.lf 1388834188 2190010999)) (.lf 1436531524 2233499746)) (.spC (.lf 1893609736 3173774926) (.lf 1893609736 3173774926))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18699904 18699904) (.lf 19220678 23701108)) (.spT (.lf 18648816 18648816) (.lf 19173799 23654228))) (.lf 30147025 37219714)) (.spT (.spT (.lf 16336639 20144157) (.lf 19009907 23634258)) (.lf 29955005 36979596))) (.spT (.spC (.spT (.lf 16330477 20177064) (.lf 18959647 23398723)) (.spT (.lf 16229613 20060078) (.lf 18885368 23324444))) (.lf 29759032 36818661))) (.spC (.spT (.spC (.spT (.lf 16117197 19932439) (.lf 18797277 23236648)) (.spT (.lf 16018095 19799188) (.lf 18724349 23163720))) (.lf 29513138 36549936)) (.spT (.spC (.spT (.lf 15973840 19799249) (.lf 18587741 22994018)) (.spT (.lf 15839299 19594645) (.lf 18515345 22921621))) (.lf 29297818 36324986)))) (.spC (.spC (.spT (.spC (.spT (.lf 15777342 19538506) (.lf 18442921 22852469)) (.spT (.lf 15644308 19336227) (.lf 18371298 22780846))) (.lf 29077488 36044121)) (.spT (.spC (.spT (.lf 15545308 19286724) (.lf 18255041 22638236)) (.spT (.lf 15525381 19252771) (.lf 18148390 22513810))) (.lf 28865347 35822522))) (.spC (.spT (.spC (.spT (.lf 15442309 19158428) (.lf 18051284 22402018)) (.spT (.lf 15311867 18960222) (.lf 17980908 22331643))) (.lf 28661971 35651426)) (.spT (.spC (.spT (.lf 15244666 18891275) (.lf 17901993 22247898)) (.spT (.lf 15185087 18834429) (.lf 17832029 22177934))) (.lf 28403898 35317617))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15070828 18755333) (.lf 17697853 22004548)) (.spT (.lf 15048719 18691069) (.lf 17671891 22004548))) (.lf 28107466 34963830)) (.spT (.spC (.spT (.lf 14939262 18548503) (.lf 17543353 21837882)) (.spT (.lf 14765978 18385483) (.lf 17500418 21803534))) (.lf 27889367 34713781))) (.spC (.spT (.spC (.spT (.lf 14815657 18420808) (.lf 17398203 21682971)) (.spT (.lf 14735847 18327619) (.lf 17304481 21572209))) (.lf 27672161 34475631)) (.spT (.spC (.spT (.lf 14651696 18226676) (.lf 17205661 21452737)) (.spT (.lf 14587559 18157112) (.lf 17130345 21369052))) (.lf 27544360 34414709)))) (.spC (.spC (.spT (.spC (.spT (.lf 14517619 18075709) (.lf 17048213 21272249)) (.spT (.lf 14415726 17983772) (.lf 17006571 21238936))) (.lf 27446312 34346045)) (.spT (.spC (.spT (.lf 14408809 18037231) (.lf 16920436 21143717)) (.spT (.lf 14293834 17858413) (.lf 16862772 21086053))) (.lf 27200199 34005777))) (.spC (.spT (.spC (.spT (.lf 14231258 17788460) (.lf 16788950 21001970)) (.spT (.lf 14182805 17742240) (.lf 16731789 20944809))) (.lf 27047900 33905983)) (.spT (.spC (.spT (.lf 14093064 17631639) (.lf 16625919 20813944)) (.spT (.lf 13963174 17469277) (.lf 16625919 20846417))) (.lf 26889879 33739987)))))) = true) :=
  ⟨c4_B4_sub_49, c4_B4_sub_50, c4_B4_sub_51, c4_B4_sub_52, c4_B4_bot_s1_0, c4_B4_sub_54⟩
