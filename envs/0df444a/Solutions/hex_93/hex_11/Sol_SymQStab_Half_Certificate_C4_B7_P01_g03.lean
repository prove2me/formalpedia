-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P01_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:18:16.379849+00:00
-- url     : https://prove2.me/submissions/cce4c946-7b1c-4f17-a77f-a52aeb66e415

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

private theorem c4_B7_sub_43_p0 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 177724011 290649596) (.lf 210635865 344954154)) (.spT (.lf 181229415 292071232) (.lf 214790418 347446887))) (.spC (.spT (.lf 184804649 293537740) (.lf 219027732 350005827)) (.spT (.lf 188085205 295782153) (.lf 222915798 352381867)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_43_p1 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 190545965 297416425) (.lf 226882637 355023345)) (.spT (.lf 193921779 299303217) (.lf 230902211 357479751))) (.spC (.spT (.lf 197443995 301572419) (.lf 234550639 360210078)) (.spT (.lf 200281912 303827332) (.lf 238475206 362980361)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_43 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 177724011 290649596) (.lf 210635865 344954154)) (.spT (.lf 181229415 292071232) (.lf 214790418 347446887))) (.spC (.spT (.lf 184804649 293537740) (.lf 219027732 350005827)) (.spT (.lf 188085205 295782153) (.lf 222915798 352381867)))) (.spC (.spC (.spT (.lf 190545965 297416425) (.lf 226882637 355023345)) (.spT (.lf 193921779 299303217) (.lf 230902211 357479751))) (.spC (.spT (.lf 197443995 301572419) (.lf 234550639 360210078)) (.spT (.lf 200281912 303827332) (.lf 238475206 362980361))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B7_sub_43_p0 c4_B7_sub_43_p1)

private theorem c4_B7_sub_44_p0 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 343071563 568943388) (.lf 343071563 568943388)) (.lf 408494512 682236788)) (.spT (.lf 358399008 579140493) (.lf 424769194 693629065))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_44_p1 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 371003842 588969005) (.lf 441753412 706309755)) (.spT (.lf 384280322 597974369) (.lf 457561686 717726841))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_44 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 343071563 568943388) (.lf 343071563 568943388)) (.lf 408494512 682236788)) (.spT (.lf 358399008 579140493) (.lf 424769194 693629065))) (.spC (.spT (.lf 371003842 588969005) (.lf 441753412 706309755)) (.spT (.lf 384280322 597974369) (.lf 457561686 717726841)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B7_sub_44_p0 c4_B7_sub_44_p1)

theorem c4_B7_sub_45 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 670623775 1147302549) (.lf 670623775 1147302549)) (.lf 794813363 1383262767)) (.spT (.lf 725764457 1187689407) (.lf 856201387 1428496047))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_46 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1304422802 2347242263) (.lf 1304422802 2347242263)) (.spC (.lf 1719466421 3266267419) (.lf 1719466421 3266267419))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_bot_s1_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B7_sub_48_p0 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 14916998 21979143) (.lf 17357961 25640588)) (.spT (.lf 14887806 21969059) (.lf 17323993 25555667))) (.lf 22261670 32877262)) (.spT (.spT (.lf 14820248 21862611) (.lf 17324125 25449246)) (.lf 22174880 32725379))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_48_p1 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14700311 21696121) (.lf 17183925 25320855)) (.spT (.lf 14643333 21576962) (.lf 17117320 25187647))) (.lf 22045370 32487888)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_48_p2 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14557250 21441984) (.lf 17016695 25031443)) (.spT (.lf 14479518 21337243) (.lf 16925829 24907535))) (.lf 21873219 32208593)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_48_p3 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14387926 21211161) (.lf 16818763 24758868)) (.spT (.lf 14303950 21100982) (.lf 16720599 24627983))) (.lf 21660858 31953760)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_48_p4 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14222034 21004160) (.lf 16624844 24510963)) (.spT (.lf 14102008 20831827) (.lf 16560156 24454361))) (.lf 21411110 31601172)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_48_p5 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14088110 20880554) (.lf 16430779 24250147)) (.spT (.lf 14001326 20741824) (.lf 16366846 24194206))) (.lf 21161175 31247097)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_48_p6 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13942006 20663857) (.lf 16223425 23959241)) (.spT (.lf 13815261 20505426) (.lf 16223425 24054300))) (.lf 20975742 31021622)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_48_p7 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13707566 20331807) (.lf 16096958 23853017)) (.spT (.lf 13667446 20310705) (.lf 16049845 23821608))) (.lf 20791923 30837804)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_48_p8 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13533010 20072932) (.lf 15891976 23549302)) (.spT (.lf 13519897 20122498) (.lf 15876576 23595500))) (.lf 20595960 30574480)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_48_p9 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13459560 20066135) (.lf 15805721 23523636)) (.spT (.lf 13354407 19892488) (.lf 15682239 23322978))) (.lf 20435680 30404183)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_48_p10 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13302492 19853621) (.lf 15621274 23270775)) (.spT (.lf 13224395 19736117) (.lf 15529564 23133210))) (.lf 20236728 30145475)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_48_p11 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13132971 19558504) (.lf 15493274 23129219)) (.spT (.lf 13091216 19578677) (.lf 15373171 22941559))) (.lf 20079244 29978148)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_48_p12 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13013725 19467667) (.lf 15282173 22810643)) (.spT (.lf 12894333 19243807) (.lf 15282173 22885263))) (.lf 19960389 29887663)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_48_p13 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12893916 19320689) (.lf 15141479 22632888)) (.spT (.lf 12803450 19151766) (.lf 15104531 22632888))) (.lf 19766974 29626553)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_48_p14 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12688366 18912657) (.lf 15038063 22554688)) (.spT (.lf 12672709 18977457) (.lf 14950293 22423032))) (.lf 19565126 29337968)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_48_p15 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12552884 18734181) (.lf 14877492 22337324)) (.spT (.lf 12607313 18881482) (.lf 14804919 22235722))) (.lf 19412868 29147646)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_48 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14916998 21979143) (.lf 17357961 25640588)) (.spT (.lf 14887806 21969059) (.lf 17323993 25555667))) (.lf 22261670 32877262)) (.spT (.spT (.lf 14820248 21862611) (.lf 17324125 25449246)) (.lf 22174880 32725379))) (.spT (.spC (.spT (.lf 14700311 21696121) (.lf 17183925 25320855)) (.spT (.lf 14643333 21576962) (.lf 17117320 25187647))) (.lf 22045370 32487888))) (.spC (.spT (.spC (.spT (.lf 14557250 21441984) (.lf 17016695 25031443)) (.spT (.lf 14479518 21337243) (.lf 16925829 24907535))) (.lf 21873219 32208593)) (.spT (.spC (.spT (.lf 14387926 21211161) (.lf 16818763 24758868)) (.spT (.lf 14303950 21100982) (.lf 16720599 24627983))) (.lf 21660858 31953760)))) (.spC (.spC (.spT (.spC (.spT (.lf 14222034 21004160) (.lf 16624844 24510963)) (.spT (.lf 14102008 20831827) (.lf 16560156 24454361))) (.lf 21411110 31601172)) (.spT (.spC (.spT (.lf 14088110 20880554) (.lf 16430779 24250147)) (.spT (.lf 14001326 20741824) (.lf 16366846 24194206))) (.lf 21161175 31247097))) (.spC (.spT (.spC (.spT (.lf 13942006 20663857) (.lf 16223425 23959241)) (.spT (.lf 13815261 20505426) (.lf 16223425 24054300))) (.lf 20975742 31021622)) (.spT (.spC (.spT (.lf 13707566 20331807) (.lf 16096958 23853017)) (.spT (.lf 13667446 20310705) (.lf 16049845 23821608))) (.lf 20791923 30837804))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13533010 20072932) (.lf 15891976 23549302)) (.spT (.lf 13519897 20122498) (.lf 15876576 23595500))) (.lf 20595960 30574480)) (.spT (.spC (.spT (.lf 13459560 20066135) (.lf 15805721 23523636)) (.spT (.lf 13354407 19892488) (.lf 15682239 23322978))) (.lf 20435680 30404183))) (.spC (.spT (.spC (.spT (.lf 13302492 19853621) (.lf 15621274 23270775)) (.spT (.lf 13224395 19736117) (.lf 15529564 23133210))) (.lf 20236728 30145475)) (.spT (.spC (.spT (.lf 13132971 19558504) (.lf 15493274 23129219)) (.spT (.lf 13091216 19578677) (.lf 15373171 22941559))) (.lf 20079244 29978148)))) (.spC (.spC (.spT (.spC (.spT (.lf 13013725 19467667) (.lf 15282173 22810643)) (.spT (.lf 12894333 19243807) (.lf 15282173 22885263))) (.lf 19960389 29887663)) (.spT (.spC (.spT (.lf 12893916 19320689) (.lf 15141479 22632888)) (.spT (.lf 12803450 19151766) (.lf 15104531 22632888))) (.lf 19766974 29626553))) (.spC (.spT (.spC (.spT (.lf 12688366 18912657) (.lf 15038063 22554688)) (.spT (.lf 12672709 18977457) (.lf 14950293 22423032))) (.lf 19565126 29337968)) (.spT (.spC (.spT (.lf 12552884 18734181) (.lf 14877492 22337324)) (.spT (.lf 12607313 18881482) (.lf 14804919 22235722))) (.lf 19412868 29147646)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩) (by decide +kernel) c4_B7_sub_48_p0 c4_B7_sub_48_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩) (by decide +kernel) c4_B7_sub_48_p2 c4_B7_sub_48_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩) (by decide +kernel) c4_B7_sub_48_p4 c4_B7_sub_48_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩) (by decide +kernel) c4_B7_sub_48_p6 c4_B7_sub_48_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) c4_B7_sub_48_p8 c4_B7_sub_48_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) c4_B7_sub_48_p10 c4_B7_sub_48_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) c4_B7_sub_48_p12 c4_B7_sub_48_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) c4_B7_sub_48_p14 c4_B7_sub_48_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 177724011 290649596) (.lf 210635865 344954154)) (.spT (.lf 181229415 292071232) (.lf 214790418 347446887))) (.spC (.spT (.lf 184804649 293537740) (.lf 219027732 350005827)) (.spT (.lf 188085205 295782153) (.lf 222915798 352381867)))) (.spC (.spC (.spT (.lf 190545965 297416425) (.lf 226882637 355023345)) (.spT (.lf 193921779 299303217) (.lf 230902211 357479751))) (.spC (.spT (.lf 197443995 301572419) (.lf 234550639 360210078)) (.spT (.lf 200281912 303827332) (.lf 238475206 362980361))))) = true) ∧
    (evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 343071563 568943388) (.lf 343071563 568943388)) (.lf 408494512 682236788)) (.spT (.lf 358399008 579140493) (.lf 424769194 693629065))) (.spC (.spT (.lf 371003842 588969005) (.lf 441753412 706309755)) (.spT (.lf 384280322 597974369) (.lf 457561686 717726841)))) = true) ∧
    (evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 670623775 1147302549) (.lf 670623775 1147302549)) (.lf 794813363 1383262767)) (.spT (.lf 725764457 1187689407) (.lf 856201387 1428496047))) = true) ∧
    (evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1304422802 2347242263) (.lf 1304422802 2347242263)) (.spC (.lf 1719466421 3266267419) (.lf 1719466421 3266267419))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14916998 21979143) (.lf 17357961 25640588)) (.spT (.lf 14887806 21969059) (.lf 17323993 25555667))) (.lf 22261670 32877262)) (.spT (.spT (.lf 14820248 21862611) (.lf 17324125 25449246)) (.lf 22174880 32725379))) (.spT (.spC (.spT (.lf 14700311 21696121) (.lf 17183925 25320855)) (.spT (.lf 14643333 21576962) (.lf 17117320 25187647))) (.lf 22045370 32487888))) (.spC (.spT (.spC (.spT (.lf 14557250 21441984) (.lf 17016695 25031443)) (.spT (.lf 14479518 21337243) (.lf 16925829 24907535))) (.lf 21873219 32208593)) (.spT (.spC (.spT (.lf 14387926 21211161) (.lf 16818763 24758868)) (.spT (.lf 14303950 21100982) (.lf 16720599 24627983))) (.lf 21660858 31953760)))) (.spC (.spC (.spT (.spC (.spT (.lf 14222034 21004160) (.lf 16624844 24510963)) (.spT (.lf 14102008 20831827) (.lf 16560156 24454361))) (.lf 21411110 31601172)) (.spT (.spC (.spT (.lf 14088110 20880554) (.lf 16430779 24250147)) (.spT (.lf 14001326 20741824) (.lf 16366846 24194206))) (.lf 21161175 31247097))) (.spC (.spT (.spC (.spT (.lf 13942006 20663857) (.lf 16223425 23959241)) (.spT (.lf 13815261 20505426) (.lf 16223425 24054300))) (.lf 20975742 31021622)) (.spT (.spC (.spT (.lf 13707566 20331807) (.lf 16096958 23853017)) (.spT (.lf 13667446 20310705) (.lf 16049845 23821608))) (.lf 20791923 30837804))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13533010 20072932) (.lf 15891976 23549302)) (.spT (.lf 13519897 20122498) (.lf 15876576 23595500))) (.lf 20595960 30574480)) (.spT (.spC (.spT (.lf 13459560 20066135) (.lf 15805721 23523636)) (.spT (.lf 13354407 19892488) (.lf 15682239 23322978))) (.lf 20435680 30404183))) (.spC (.spT (.spC (.spT (.lf 13302492 19853621) (.lf 15621274 23270775)) (.spT (.lf 13224395 19736117) (.lf 15529564 23133210))) (.lf 20236728 30145475)) (.spT (.spC (.spT (.lf 13132971 19558504) (.lf 15493274 23129219)) (.spT (.lf 13091216 19578677) (.lf 15373171 22941559))) (.lf 20079244 29978148)))) (.spC (.spC (.spT (.spC (.spT (.lf 13013725 19467667) (.lf 15282173 22810643)) (.spT (.lf 12894333 19243807) (.lf 15282173 22885263))) (.lf 19960389 29887663)) (.spT (.spC (.spT (.lf 12893916 19320689) (.lf 15141479 22632888)) (.spT (.lf 12803450 19151766) (.lf 15104531 22632888))) (.lf 19766974 29626553))) (.spC (.spT (.spC (.spT (.lf 12688366 18912657) (.lf 15038063 22554688)) (.spT (.lf 12672709 18977457) (.lf 14950293 22423032))) (.lf 19565126 29337968)) (.spT (.spC (.spT (.lf 12552884 18734181) (.lf 14877492 22337324)) (.spT (.lf 12607313 18881482) (.lf 14804919 22235722))) (.lf 19412868 29147646)))))) = true) :=
  ⟨c4_B7_sub_43, c4_B7_sub_44, c4_B7_sub_45, c4_B7_sub_46, c4_B7_bot_s1_0, c4_B7_sub_48⟩
