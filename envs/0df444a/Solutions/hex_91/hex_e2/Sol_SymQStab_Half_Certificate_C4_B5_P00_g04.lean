-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P00_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:36:39.813798+00:00
-- url     : https://prove2.me/submissions/d70128c7-2f71-4a5a-addd-5396ecb79017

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

private theorem c4_B5_sub_20_p0 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 159223058 247820112) (.lf 188272992 294520639)) (.spT (.lf 160158747 247176871) (.lf 189379396 294151838))) (.spC (.spT (.lf 160885936 246853083) (.lf 190679628 294150569)) (.spT (.lf 161988974 246715568) (.lf 191986932 294337327)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_20_p1 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 162798724 246918939) (.lf 193394308 294889793)) (.spT (.lf 164376862 247515627) (.lf 194817022 295458879))) (.spC (.spT (.lf 164898323 247902347) (.lf 196344050 296221390)) (.spT (.lf 166110217 248413033) (.lf 197787049 297087190)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_20 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 159223058 247820112) (.lf 188272992 294520639)) (.spT (.lf 160158747 247176871) (.lf 189379396 294151838))) (.spC (.spT (.lf 160885936 246853083) (.lf 190679628 294150569)) (.spT (.lf 161988974 246715568) (.lf 191986932 294337327)))) (.spC (.spC (.spT (.lf 162798724 246918939) (.lf 193394308 294889793)) (.spT (.lf 164376862 247515627) (.lf 194817022 295458879))) (.spC (.spT (.lf 164898323 247902347) (.lf 196344050 296221390)) (.spT (.lf 166110217 248413033) (.lf 197787049 297087190))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B5_sub_20_p0 c4_B5_sub_20_p1)

theorem c4_B5_sub_21 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 304380224 485322789) (.lf 360746932 582555360)) (.spT (.lf 309772787 487342226) (.lf 367138118 584863289))) (.spC (.spT (.lf 314128602 489476832) (.lf 374032196 588829134)) (.spT (.lf 321186329 494742418) (.lf 380665279 592882685)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_22 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 587011437 987065665) (.lf 587011437 987065665)) (.lf 695717259 1193606726)) (.spT (.lf 610398347 999733574) (.lf 723435078 1208851526))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_23 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1122309961 2065875194) (.lf 1122309961 2065875194)) (.lf 1317941973 2518917747)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_bot_s0_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B5_sub_25_p0 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 16730222 24234086) (.lf 20790955 30162757)) (.spT (.lf 16616189 24112224) (.lf 20649245 29919824))) (.spC (.spT (.lf 16343035 23750616) (.lf 20508907 29678972)) (.spT (.lf 16231642 23571356) (.lf 20369119 29459305)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_25_p1 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 16121496 23374579) (.lf 20230896 29222573)) (.spT (.lf 16027310 23113490) (.lf 20112702 29005883))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_25_p2 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 15918158 22879747) (.lf 19975727 28810041)) (.spT (.spC (.lf 15747495 22700262) (.lf 15747495 22700262)) (.lf 19858910 28595876))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_25_p3 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 15578348 22387345) (.lf 19742857 28402746)) (.spT (.spC (.lf 15487247 22230097) (.lf 15487247 22230097)) (.lf 19627402 28210321))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_25_p4 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 15411860 22087145) (.lf 15411860 22087145)) (.lf 19531862 28038259)) (.spT (.spC (.lf 15245969 21855878) (.lf 15245969 21855878)) (.lf 19417751 27848075))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_25_p5 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 15164657 21718643) (.spT (.lf 16107663 16107663) (.lf 15135039 21659406))) (.lf 19314190 27678882)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_25_p6 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16033291 16033291) (.lf 15075191 21572970)) (.spT (.lf 15959869 15959869) (.lf 15023765 21484811))) (.lf 19210604 27509376)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_25_p7 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15887381 15887381) (.lf 14964399 21396047)) (.spT (.lf 15815809 15815809) (.lf 14920643 21308536))) (.lf 19117092 27340968)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_25_p8 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15745135 15745135) (.lf 14862516 21228431)) (.spT (.lf 15675342 15675342) (.lf 14804459 21141346))) (.lf 19024020 27173438)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_25 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 16730222 24234086) (.lf 20790955 30162757)) (.spT (.lf 16616189 24112224) (.lf 20649245 29919824))) (.spC (.spT (.lf 16343035 23750616) (.lf 20508907 29678972)) (.spT (.lf 16231642 23571356) (.lf 20369119 29459305)))) (.spC (.spC (.spT (.lf 16121496 23374579) (.lf 20230896 29222573)) (.spT (.lf 16027310 23113490) (.lf 20112702 29005883))) (.spC (.spT (.lf 15918158 22879747) (.lf 19975727 28810041)) (.spT (.spC (.lf 15747495 22700262) (.lf 15747495 22700262)) (.lf 19858910 28595876))))) (.spC (.spC (.spC (.spT (.lf 15578348 22387345) (.lf 19742857 28402746)) (.spT (.spC (.lf 15487247 22230097) (.lf 15487247 22230097)) (.lf 19627402 28210321))) (.spC (.spT (.spC (.lf 15411860 22087145) (.lf 15411860 22087145)) (.lf 19531862 28038259)) (.spT (.spC (.lf 15245969 21855878) (.lf 15245969 21855878)) (.lf 19417751 27848075)))) (.spC (.spC (.spT (.spC (.lf 15164657 21718643) (.spT (.lf 16107663 16107663) (.lf 15135039 21659406))) (.lf 19314190 27678882)) (.spT (.spC (.spT (.lf 16033291 16033291) (.lf 15075191 21572970)) (.spT (.lf 15959869 15959869) (.lf 15023765 21484811))) (.lf 19210604 27509376))) (.spC (.spT (.spC (.spT (.lf 15887381 15887381) (.lf 14964399 21396047)) (.spT (.lf 15815809 15815809) (.lf 14920643 21308536))) (.lf 19117092 27340968)) (.spT (.spC (.spT (.lf 15745135 15745135) (.lf 14862516 21228431)) (.spT (.lf 15675342 15675342) (.lf 14804459 21141346))) (.lf 19024020 27173438)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B5_sub_25_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩) (by decide +kernel) c4_B5_sub_25_p1 c4_B5_sub_25_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩) (by decide +kernel) c4_B5_sub_25_p3 c4_B5_sub_25_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩) (by decide +kernel) c4_B5_sub_25_p5 c4_B5_sub_25_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩) (by decide +kernel) c4_B5_sub_25_p7 c4_B5_sub_25_p8))))

private theorem c4_B5_sub_26_p0 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15606415 15606415) (.lf 14766099 21059615)) (.spT (.lf 15538336 15538336) (.lf 14693928 20973011))) (.lf 18919082 27016863)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_26_p1 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15471092 15471092) (.lf 14661084 20889889)) (.spT (.lf 15404665 15404665) (.lf 14604148 20818719))) (.lf 18845323 26869346)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_26_p2 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15339042 15339042) (.lf 14561167 20743670)) (.spT (.lf 15274209 15274209) (.lf 14511591 20665765))) (.lf 18753304 26722259)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_26_p3 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15210150 15210150) (.lf 14476180 20598504)) (.spT (.lf 15146852 15146852) (.lf 14419797 20513930))) (.lf 18662003 26576177)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_26_p4 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12249843 17413715) (.lf 14385137 20448080)) (.spT (.lf 12202546 17342119) (.lf 14329596 20364768))) (.lf 18571120 26430646)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_26_p5 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12166705 17280276) (.lf 14287506 20294047)) (.spT (.lf 12131371 17219873) (.lf 14246013 20224891))) (.lf 18498647 26294760)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_26_p6 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12084258 17147787) (.lf 14190689 20141135)) (.spT (.lf 12049062 17046125) (.lf 14149357 20086025))) (.lf 18426808 26159876)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_26_p7 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11958584 16986349) (.lf 14107823 20017327)) (.spT (.lf 11923720 16912924) (.lf 14066692 19935065))) (.lf 18337008 26034157)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_26_p8 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11889358 16842091) (.lf 14026155 19882918)) (.spT (.lf 11854627 16782687) (.lf 13985182 19814631))) (.lf 18266361 25910014)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_26_p9 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11804212 16728561) (.lf 13957868 19754583)) (.spT (.lf 11758192 16645182) (.lf 13903451 19686562))) (.lf 18195147 25785390)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_26_p10 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11723811 16586899) (.lf 13862797 19619386)) (.spT (.lf 11689430 16528037) (.lf 13822144 19551631))) (.lf 18124210 25661250)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_26_p11 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11639745 16461133) (.lf 13795253 19505788)) (.spT (.lf 11594188 16392060) (.lf 13741260 19424799))) (.lf 18053550 25537596)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_26_p12 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11571673 16340379) (.lf 13714575 19367229)) (.spT (.lf 11526294 16271785) (.lf 13660793 19313446))) (.lf 17983161 25414484)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_26_p13 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11471806 16196941) (.lf 13627761 19231247)) (.spT (.lf 11422923 16109945) (.lf 13601248 19191478))) (.lf 17913052 25309319)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_26_p14 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11389544 16053482) (.lf 13561503 19126010)) (.spT (.lf 11356241 16009594) (.lf 13521850 19073138))) (.lf 17860708 25195860)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_26_p15 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11323025 15951940) (.lf 13482299 19006524)) (.spT (.lf 11300910 15905241) (.lf 13455967 18953859))) (.lf 17791076 25082707)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_26 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15606415 15606415) (.lf 14766099 21059615)) (.spT (.lf 15538336 15538336) (.lf 14693928 20973011))) (.lf 18919082 27016863)) (.spT (.spC (.spT (.lf 15471092 15471092) (.lf 14661084 20889889)) (.spT (.lf 15404665 15404665) (.lf 14604148 20818719))) (.lf 18845323 26869346))) (.spC (.spT (.spC (.spT (.lf 15339042 15339042) (.lf 14561167 20743670)) (.spT (.lf 15274209 15274209) (.lf 14511591 20665765))) (.lf 18753304 26722259)) (.spT (.spC (.spT (.lf 15210150 15210150) (.lf 14476180 20598504)) (.spT (.lf 15146852 15146852) (.lf 14419797 20513930))) (.lf 18662003 26576177)))) (.spC (.spC (.spT (.spC (.spT (.lf 12249843 17413715) (.lf 14385137 20448080)) (.spT (.lf 12202546 17342119) (.lf 14329596 20364768))) (.lf 18571120 26430646)) (.spT (.spC (.spT (.lf 12166705 17280276) (.lf 14287506 20294047)) (.spT (.lf 12131371 17219873) (.lf 14246013 20224891))) (.lf 18498647 26294760))) (.spC (.spT (.spC (.spT (.lf 12084258 17147787) (.lf 14190689 20141135)) (.spT (.lf 12049062 17046125) (.lf 14149357 20086025))) (.lf 18426808 26159876)) (.spT (.spC (.spT (.lf 11958584 16986349) (.lf 14107823 20017327)) (.spT (.lf 11923720 16912924) (.lf 14066692 19935065))) (.lf 18337008 26034157))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11889358 16842091) (.lf 14026155 19882918)) (.spT (.lf 11854627 16782687) (.lf 13985182 19814631))) (.lf 18266361 25910014)) (.spT (.spC (.spT (.lf 11804212 16728561) (.lf 13957868 19754583)) (.spT (.lf 11758192 16645182) (.lf 13903451 19686562))) (.lf 18195147 25785390))) (.spC (.spT (.spC (.spT (.lf 11723811 16586899) (.lf 13862797 19619386)) (.spT (.lf 11689430 16528037) (.lf 13822144 19551631))) (.lf 18124210 25661250)) (.spT (.spC (.spT (.lf 11639745 16461133) (.lf 13795253 19505788)) (.spT (.lf 11594188 16392060) (.lf 13741260 19424799))) (.lf 18053550 25537596)))) (.spC (.spC (.spT (.spC (.spT (.lf 11571673 16340379) (.lf 13714575 19367229)) (.spT (.lf 11526294 16271785) (.lf 13660793 19313446))) (.lf 17983161 25414484)) (.spT (.spC (.spT (.lf 11471806 16196941) (.lf 13627761 19231247)) (.spT (.lf 11422923 16109945) (.lf 13601248 19191478))) (.lf 17913052 25309319))) (.spC (.spT (.spC (.spT (.lf 11389544 16053482) (.lf 13561503 19126010)) (.spT (.lf 11356241 16009594) (.lf 13521850 19073138))) (.lf 17860708 25195860)) (.spT (.spC (.spT (.lf 11323025 15951940) (.lf 13482299 19006524)) (.spT (.lf 11300910 15905241) (.lf 13455967 18953859))) (.lf 17791076 25082707)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩) (by decide +kernel) c4_B5_sub_26_p0 c4_B5_sub_26_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩) (by decide +kernel) c4_B5_sub_26_p2 c4_B5_sub_26_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩) (by decide +kernel) c4_B5_sub_26_p4 c4_B5_sub_26_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩) (by decide +kernel) c4_B5_sub_26_p6 c4_B5_sub_26_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩) (by decide +kernel) c4_B5_sub_26_p8 c4_B5_sub_26_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩) (by decide +kernel) c4_B5_sub_26_p10 c4_B5_sub_26_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩) (by decide +kernel) c4_B5_sub_26_p12 c4_B5_sub_26_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩) (by decide +kernel) c4_B5_sub_26_p14 c4_B5_sub_26_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 159223058 247820112) (.lf 188272992 294520639)) (.spT (.lf 160158747 247176871) (.lf 189379396 294151838))) (.spC (.spT (.lf 160885936 246853083) (.lf 190679628 294150569)) (.spT (.lf 161988974 246715568) (.lf 191986932 294337327)))) (.spC (.spC (.spT (.lf 162798724 246918939) (.lf 193394308 294889793)) (.spT (.lf 164376862 247515627) (.lf 194817022 295458879))) (.spC (.spT (.lf 164898323 247902347) (.lf 196344050 296221390)) (.spT (.lf 166110217 248413033) (.lf 197787049 297087190))))) = true) ∧
    (evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 304380224 485322789) (.lf 360746932 582555360)) (.spT (.lf 309772787 487342226) (.lf 367138118 584863289))) (.spC (.spT (.lf 314128602 489476832) (.lf 374032196 588829134)) (.spT (.lf 321186329 494742418) (.lf 380665279 592882685)))) = true) ∧
    (evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 587011437 987065665) (.lf 587011437 987065665)) (.lf 695717259 1193606726)) (.spT (.lf 610398347 999733574) (.lf 723435078 1208851526))) = true) ∧
    (evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1122309961 2065875194) (.lf 1122309961 2065875194)) (.lf 1317941973 2518917747)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 16730222 24234086) (.lf 20790955 30162757)) (.spT (.lf 16616189 24112224) (.lf 20649245 29919824))) (.spC (.spT (.lf 16343035 23750616) (.lf 20508907 29678972)) (.spT (.lf 16231642 23571356) (.lf 20369119 29459305)))) (.spC (.spC (.spT (.lf 16121496 23374579) (.lf 20230896 29222573)) (.spT (.lf 16027310 23113490) (.lf 20112702 29005883))) (.spC (.spT (.lf 15918158 22879747) (.lf 19975727 28810041)) (.spT (.spC (.lf 15747495 22700262) (.lf 15747495 22700262)) (.lf 19858910 28595876))))) (.spC (.spC (.spC (.spT (.lf 15578348 22387345) (.lf 19742857 28402746)) (.spT (.spC (.lf 15487247 22230097) (.lf 15487247 22230097)) (.lf 19627402 28210321))) (.spC (.spT (.spC (.lf 15411860 22087145) (.lf 15411860 22087145)) (.lf 19531862 28038259)) (.spT (.spC (.lf 15245969 21855878) (.lf 15245969 21855878)) (.lf 19417751 27848075)))) (.spC (.spC (.spT (.spC (.lf 15164657 21718643) (.spT (.lf 16107663 16107663) (.lf 15135039 21659406))) (.lf 19314190 27678882)) (.spT (.spC (.spT (.lf 16033291 16033291) (.lf 15075191 21572970)) (.spT (.lf 15959869 15959869) (.lf 15023765 21484811))) (.lf 19210604 27509376))) (.spC (.spT (.spC (.spT (.lf 15887381 15887381) (.lf 14964399 21396047)) (.spT (.lf 15815809 15815809) (.lf 14920643 21308536))) (.lf 19117092 27340968)) (.spT (.spC (.spT (.lf 15745135 15745135) (.lf 14862516 21228431)) (.spT (.lf 15675342 15675342) (.lf 14804459 21141346))) (.lf 19024020 27173438)))))) = true) ∧
    (evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15606415 15606415) (.lf 14766099 21059615)) (.spT (.lf 15538336 15538336) (.lf 14693928 20973011))) (.lf 18919082 27016863)) (.spT (.spC (.spT (.lf 15471092 15471092) (.lf 14661084 20889889)) (.spT (.lf 15404665 15404665) (.lf 14604148 20818719))) (.lf 18845323 26869346))) (.spC (.spT (.spC (.spT (.lf 15339042 15339042) (.lf 14561167 20743670)) (.spT (.lf 15274209 15274209) (.lf 14511591 20665765))) (.lf 18753304 26722259)) (.spT (.spC (.spT (.lf 15210150 15210150) (.lf 14476180 20598504)) (.spT (.lf 15146852 15146852) (.lf 14419797 20513930))) (.lf 18662003 26576177)))) (.spC (.spC (.spT (.spC (.spT (.lf 12249843 17413715) (.lf 14385137 20448080)) (.spT (.lf 12202546 17342119) (.lf 14329596 20364768))) (.lf 18571120 26430646)) (.spT (.spC (.spT (.lf 12166705 17280276) (.lf 14287506 20294047)) (.spT (.lf 12131371 17219873) (.lf 14246013 20224891))) (.lf 18498647 26294760))) (.spC (.spT (.spC (.spT (.lf 12084258 17147787) (.lf 14190689 20141135)) (.spT (.lf 12049062 17046125) (.lf 14149357 20086025))) (.lf 18426808 26159876)) (.spT (.spC (.spT (.lf 11958584 16986349) (.lf 14107823 20017327)) (.spT (.lf 11923720 16912924) (.lf 14066692 19935065))) (.lf 18337008 26034157))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11889358 16842091) (.lf 14026155 19882918)) (.spT (.lf 11854627 16782687) (.lf 13985182 19814631))) (.lf 18266361 25910014)) (.spT (.spC (.spT (.lf 11804212 16728561) (.lf 13957868 19754583)) (.spT (.lf 11758192 16645182) (.lf 13903451 19686562))) (.lf 18195147 25785390))) (.spC (.spT (.spC (.spT (.lf 11723811 16586899) (.lf 13862797 19619386)) (.spT (.lf 11689430 16528037) (.lf 13822144 19551631))) (.lf 18124210 25661250)) (.spT (.spC (.spT (.lf 11639745 16461133) (.lf 13795253 19505788)) (.spT (.lf 11594188 16392060) (.lf 13741260 19424799))) (.lf 18053550 25537596)))) (.spC (.spC (.spT (.spC (.spT (.lf 11571673 16340379) (.lf 13714575 19367229)) (.spT (.lf 11526294 16271785) (.lf 13660793 19313446))) (.lf 17983161 25414484)) (.spT (.spC (.spT (.lf 11471806 16196941) (.lf 13627761 19231247)) (.spT (.lf 11422923 16109945) (.lf 13601248 19191478))) (.lf 17913052 25309319))) (.spC (.spT (.spC (.spT (.lf 11389544 16053482) (.lf 13561503 19126010)) (.spT (.lf 11356241 16009594) (.lf 13521850 19073138))) (.lf 17860708 25195860)) (.spT (.spC (.spT (.lf 11323025 15951940) (.lf 13482299 19006524)) (.spT (.lf 11300910 15905241) (.lf 13455967 18953859))) (.lf 17791076 25082707)))))) = true) :=
  ⟨c4_B5_sub_20, c4_B5_sub_21, c4_B5_sub_22, c4_B5_sub_23, c4_B5_bot_s0_3, c4_B5_sub_25, c4_B5_sub_26⟩
