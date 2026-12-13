-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P04_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:13:15.119258+00:00
-- url     : https://prove2.me/submissions/ede94138-5348-43f5-91d6-e52ad69a6ec6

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
import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

theorem c4_B3_sub_86 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1242180711 1670567889) (.lf 1358966932 1861672614)) (.spT (.lf 1269078325 1650525301) (.lf 1388393381 1834921297))) (.spC (.lf 1805470742 2567810120) (.lf 1805470742 2567810120))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_bot_s1_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B3_sub_88_p0 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 17639116 17639116) (.lf 18857703 21164102)) (.spT (.lf 17616069 17616069) (.lf 18830160 21136559))) (.lf 28855502 32352335)) (.spT (.spT (.lf 17581744 17581744) (.lf 18775101 21132517)) (.lf 28813274 32286042))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_88_p1 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17536434 17536434) (.lf 18765929 21052718)) (.spT (.lf 17491638 17491638) (.lf 18738467 21006948))) (.lf 28771101 32208227)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_88_p2 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17447349 17447349) (.lf 18710986 20958056)) (.spT (.lf 17403561 17403561) (.lf 18656223 20885038))) (.lf 28686866 32099158)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_88_p3 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17360265 17360265) (.lf 18628930 20854375)) (.spT (.lf 17317456 17317456) (.lf 18610720 20817955))) (.lf 28616898 32004724)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_88_p4 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17275126 17275126) (.lf 18565570 20764658)) (.spT (.lf 17233269 17233269) (.lf 18529238 20728326))) (.lf 28547473 32072133)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_88_p5 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17191878 17191878) (.lf 18507444 20667089)) (.spT (.lf 17150947 17150947) (.lf 18471542 20631187))) (.lf 28491770 31991993)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_88_p6 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17110469 17110469) (.lf 18435360 20573800)) (.spT (.lf 17070439 17070439) (.lf 18399563 20538003))) (.lf 28591632 31883446)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_88_p7 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17030851 17030851) (.lf 18372637 20492993)) (.spT (.lf 16991699 16991699) (.lf 18345828 20448313))) (.lf 28458285 31795024)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_88_p8 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16952976 16952976) (.lf 18320130 20409035)) (.spT (.lf 16914677 16914677) (.lf 18284383 20364352))) (.lf 28434677 31701326)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_88_p9 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16876797 16876797) (.lf 18257625 20324872)) (.spT (.lf 16839331 16839331) (.lf 18230868 20280276))) (.lf 28379195 31621887)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_88_p10 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16802272 16802272) (.lf 18203267 20247875)) (.spT (.lf 16765616 16765616) (.lf 18167749 20194597))) (.lf 28369393 31588244)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_88_p11 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16729357 16729357) (.lf 18141162 20161705)) (.spT (.lf 16693490 16693490) (.lf 18114575 20126256))) (.lf 28314038 31543047)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_88_p12 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16658011 16658011) (.lf 18096816 20086837)) (.spT (.lf 16622915 16622915) (.lf 18061436 20051457))) (.lf 28349201 31463596)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_88_p13 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16588196 16588196) (.lf 18032708 20009520)) (.spT (.lf 16553850 16553850) (.lf 18015132 19974369))) (.lf 28307714 31387382)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_88_p14 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16519872 16519872) (.lf 17988726 19935240)) (.spT (.lf 16486258 16486258) (.lf 17962414 19900157))) (.lf 28252439 31308427)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_88_p15 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16453004 16453004) (.lf 17936114 19860905)) (.spT (.lf 16420104 16420104) (.lf 17918599 19834632))) (.lf 28211074 31243714)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_88 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17639116 17639116) (.lf 18857703 21164102)) (.spT (.lf 17616069 17616069) (.lf 18830160 21136559))) (.lf 28855502 32352335)) (.spT (.spT (.lf 17581744 17581744) (.lf 18775101 21132517)) (.lf 28813274 32286042))) (.spT (.spC (.spT (.lf 17536434 17536434) (.lf 18765929 21052718)) (.spT (.lf 17491638 17491638) (.lf 18738467 21006948))) (.lf 28771101 32208227))) (.spC (.spT (.spC (.spT (.lf 17447349 17447349) (.lf 18710986 20958056)) (.spT (.lf 17403561 17403561) (.lf 18656223 20885038))) (.lf 28686866 32099158)) (.spT (.spC (.spT (.lf 17360265 17360265) (.lf 18628930 20854375)) (.spT (.lf 17317456 17317456) (.lf 18610720 20817955))) (.lf 28616898 32004724)))) (.spC (.spC (.spT (.spC (.spT (.lf 17275126 17275126) (.lf 18565570 20764658)) (.spT (.lf 17233269 17233269) (.lf 18529238 20728326))) (.lf 28547473 32072133)) (.spT (.spC (.spT (.lf 17191878 17191878) (.lf 18507444 20667089)) (.spT (.lf 17150947 17150947) (.lf 18471542 20631187))) (.lf 28491770 31991993))) (.spC (.spT (.spC (.spT (.lf 17110469 17110469) (.lf 18435360 20573800)) (.spT (.lf 17070439 17070439) (.lf 18399563 20538003))) (.lf 28591632 31883446)) (.spT (.spC (.spT (.lf 17030851 17030851) (.lf 18372637 20492993)) (.spT (.lf 16991699 16991699) (.lf 18345828 20448313))) (.lf 28458285 31795024))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16952976 16952976) (.lf 18320130 20409035)) (.spT (.lf 16914677 16914677) (.lf 18284383 20364352))) (.lf 28434677 31701326)) (.spT (.spC (.spT (.lf 16876797 16876797) (.lf 18257625 20324872)) (.spT (.lf 16839331 16839331) (.lf 18230868 20280276))) (.lf 28379195 31621887))) (.spC (.spT (.spC (.spT (.lf 16802272 16802272) (.lf 18203267 20247875)) (.spT (.lf 16765616 16765616) (.lf 18167749 20194597))) (.lf 28369393 31588244)) (.spT (.spC (.spT (.lf 16729357 16729357) (.lf 18141162 20161705)) (.spT (.lf 16693490 16693490) (.lf 18114575 20126256))) (.lf 28314038 31543047)))) (.spC (.spC (.spT (.spC (.spT (.lf 16658011 16658011) (.lf 18096816 20086837)) (.spT (.lf 16622915 16622915) (.lf 18061436 20051457))) (.lf 28349201 31463596)) (.spT (.spC (.spT (.lf 16588196 16588196) (.lf 18032708 20009520)) (.spT (.lf 16553850 16553850) (.lf 18015132 19974369))) (.lf 28307714 31387382))) (.spC (.spT (.spC (.spT (.lf 16519872 16519872) (.lf 17988726 19935240)) (.spT (.lf 16486258 16486258) (.lf 17962414 19900157))) (.lf 28252439 31308427)) (.spT (.spC (.spT (.lf 16453004 16453004) (.lf 17936114 19860905)) (.spT (.lf 16420104 16420104) (.lf 17918599 19834632))) (.lf 28211074 31243714)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) c4_B3_sub_88_p0 c4_B3_sub_88_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) c4_B3_sub_88_p2 c4_B3_sub_88_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) c4_B3_sub_88_p4 c4_B3_sub_88_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) c4_B3_sub_88_p6 c4_B3_sub_88_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) c4_B3_sub_88_p8 c4_B3_sub_88_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) c4_B3_sub_88_p10 c4_B3_sub_88_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) c4_B3_sub_88_p12 c4_B3_sub_88_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) c4_B3_sub_88_p14 c4_B3_sub_88_p15))))

private theorem c4_B3_sub_89_p0 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16387555 16387555) (.lf 17884887 19795530)) (.spT (.lf 16355353 16355353) (.lf 17867404 19760564))) (.lf 28157999 31168212)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_89_p1 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16323493 16323493) (.lf 17839967 19717519)) (.spT (.lf 16291971 16291971) (.lf 17822545 19691386))) (.lf 28175465 31140214)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_89_p2 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16260783 16260783) (.lf 17795009 19650938)) (.spT (.lf 16229925 16229925) (.lf 17768980 19616233))) (.lf 28134219 31120603)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_89_p3 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15185963 16742899) (.lf 17751628 19585934)) (.spT (.lf 15163729 16712408) (.lf 17725637 19551279))) (.lf 28137832 31056133)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_89_p4 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15079804 16616166) (.lf 17708394 19521449)) (.spT (.lf 15065078 16593063) (.lf 17691101 19495509))) (.lf 28083009 30977947)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_89_p5 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15050366 16562900) (.lf 17673824 19462511)) (.spT (.lf 15035654 16531181) (.lf 17656548 19427958))) (.lf 28055584 30916459)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_89_p6 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15003587 16501180) (.lf 17618891 19391779)) (.spT (.lf 14988963 16469652) (.lf 17601718 19357434))) (.lf 28028159 30944277)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_89_p7 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14967028 16454904) (.lf 17575960 19338460)) (.spT (.lf 14952426 16423423) (.lf 17558812 19304165))) (.lf 28076274 30891199)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_89_p8 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14938044 16396502) (.lf 17541923 19274474)) (.spT (.lf 14923456 16373617) (.lf 17524792 19248778))) (.lf 28049268 30841797)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_89_p9 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14905708 16344190) (.lf 17503951 19215932)) (.spT (.lf 14891209 16312929) (.lf 17486924 19181878))) (.lf 28021890 30780521)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_89_p10 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14879792 16296111) (.lf 17473517 19162860)) (.spT (.lf 14857963 16266138) (.lf 17447884 19128682))) (.lf 27980875 30727611)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_89_p11 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14854892 16241437) (.lf 17444277 19103389)) (.spT (.lf 14825964 16213039) (.lf 17410306 19069417))) (.spC (.lf 28042292 30766300) (.lf 28042292 30766300))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_89_p12 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14811499 16194143) (.lf 17393320 19047735)) (.spT (.lf 14668455 16110656) (.lf 17384836 19030766))) (.spC (.lf 28014933 30716237) (.lf 28014933 30716237))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_89_p13 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14646982 16081933) (.lf 17359386 18997767)) (.spT (.lf 14639827 16057916) (.lf 17350906 18972326))) (.spC (.lf 28001254 30669052) (.lf 28001254 30669052))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_89_p14 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14625537 16039140) (.lf 17333970 18950705)) (.spT (.lf 14611240 16016570) (.lf 17317025 18925289))) (.spC (.lf 27973922 30619071) (.lf 27973922 30619071))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_89_p15 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14596964 15989087) (.lf 17300106 18894964)) (.spT (.lf 14575530 15967950) (.lf 17274702 18869560))) (.spC (.lf 27960270 30583038) (.lf 27960270 30583038))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_89 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16387555 16387555) (.lf 17884887 19795530)) (.spT (.lf 16355353 16355353) (.lf 17867404 19760564))) (.lf 28157999 31168212)) (.spT (.spC (.spT (.lf 16323493 16323493) (.lf 17839967 19717519)) (.spT (.lf 16291971 16291971) (.lf 17822545 19691386))) (.lf 28175465 31140214))) (.spC (.spT (.spC (.spT (.lf 16260783 16260783) (.lf 17795009 19650938)) (.spT (.lf 16229925 16229925) (.lf 17768980 19616233))) (.lf 28134219 31120603)) (.spT (.spC (.spT (.lf 15185963 16742899) (.lf 17751628 19585934)) (.spT (.lf 15163729 16712408) (.lf 17725637 19551279))) (.lf 28137832 31056133)))) (.spC (.spC (.spT (.spC (.spT (.lf 15079804 16616166) (.lf 17708394 19521449)) (.spT (.lf 15065078 16593063) (.lf 17691101 19495509))) (.lf 28083009 30977947)) (.spT (.spC (.spT (.lf 15050366 16562900) (.lf 17673824 19462511)) (.spT (.lf 15035654 16531181) (.lf 17656548 19427958))) (.lf 28055584 30916459))) (.spC (.spT (.spC (.spT (.lf 15003587 16501180) (.lf 17618891 19391779)) (.spT (.lf 14988963 16469652) (.lf 17601718 19357434))) (.lf 28028159 30944277)) (.spT (.spC (.spT (.lf 14967028 16454904) (.lf 17575960 19338460)) (.spT (.lf 14952426 16423423) (.lf 17558812 19304165))) (.lf 28076274 30891199))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14938044 16396502) (.lf 17541923 19274474)) (.spT (.lf 14923456 16373617) (.lf 17524792 19248778))) (.lf 28049268 30841797)) (.spT (.spC (.spT (.lf 14905708 16344190) (.lf 17503951 19215932)) (.spT (.lf 14891209 16312929) (.lf 17486924 19181878))) (.lf 28021890 30780521))) (.spC (.spT (.spC (.spT (.lf 14879792 16296111) (.lf 17473517 19162860)) (.spT (.lf 14857963 16266138) (.lf 17447884 19128682))) (.lf 27980875 30727611)) (.spT (.spC (.spT (.lf 14854892 16241437) (.lf 17444277 19103389)) (.spT (.lf 14825964 16213039) (.lf 17410306 19069417))) (.spC (.lf 28042292 30766300) (.lf 28042292 30766300))))) (.spC (.spC (.spT (.spC (.spT (.lf 14811499 16194143) (.lf 17393320 19047735)) (.spT (.lf 14668455 16110656) (.lf 17384836 19030766))) (.spC (.lf 28014933 30716237) (.lf 28014933 30716237))) (.spT (.spC (.spT (.lf 14646982 16081933) (.lf 17359386 18997767)) (.spT (.lf 14639827 16057916) (.lf 17350906 18972326))) (.spC (.lf 28001254 30669052) (.lf 28001254 30669052)))) (.spC (.spT (.spC (.spT (.lf 14625537 16039140) (.lf 17333970 18950705)) (.spT (.lf 14611240 16016570) (.lf 17317025 18925289))) (.spC (.lf 27973922 30619071) (.lf 27973922 30619071))) (.spT (.spC (.spT (.lf 14596964 15989087) (.lf 17300106 18894964)) (.spT (.lf 14575530 15967950) (.lf 17274702 18869560))) (.spC (.lf 27960270 30583038) (.lf 27960270 30583038))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) c4_B3_sub_89_p0 c4_B3_sub_89_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) c4_B3_sub_89_p2 c4_B3_sub_89_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) c4_B3_sub_89_p4 c4_B3_sub_89_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) c4_B3_sub_89_p6 c4_B3_sub_89_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) c4_B3_sub_89_p8 c4_B3_sub_89_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) c4_B3_sub_89_p10 c4_B3_sub_89_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) c4_B3_sub_89_p12 c4_B3_sub_89_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) c4_B3_sub_89_p14 c4_B3_sub_89_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1242180711 1670567889) (.lf 1358966932 1861672614)) (.spT (.lf 1269078325 1650525301) (.lf 1388393381 1834921297))) (.spC (.lf 1805470742 2567810120) (.lf 1805470742 2567810120))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17639116 17639116) (.lf 18857703 21164102)) (.spT (.lf 17616069 17616069) (.lf 18830160 21136559))) (.lf 28855502 32352335)) (.spT (.spT (.lf 17581744 17581744) (.lf 18775101 21132517)) (.lf 28813274 32286042))) (.spT (.spC (.spT (.lf 17536434 17536434) (.lf 18765929 21052718)) (.spT (.lf 17491638 17491638) (.lf 18738467 21006948))) (.lf 28771101 32208227))) (.spC (.spT (.spC (.spT (.lf 17447349 17447349) (.lf 18710986 20958056)) (.spT (.lf 17403561 17403561) (.lf 18656223 20885038))) (.lf 28686866 32099158)) (.spT (.spC (.spT (.lf 17360265 17360265) (.lf 18628930 20854375)) (.spT (.lf 17317456 17317456) (.lf 18610720 20817955))) (.lf 28616898 32004724)))) (.spC (.spC (.spT (.spC (.spT (.lf 17275126 17275126) (.lf 18565570 20764658)) (.spT (.lf 17233269 17233269) (.lf 18529238 20728326))) (.lf 28547473 32072133)) (.spT (.spC (.spT (.lf 17191878 17191878) (.lf 18507444 20667089)) (.spT (.lf 17150947 17150947) (.lf 18471542 20631187))) (.lf 28491770 31991993))) (.spC (.spT (.spC (.spT (.lf 17110469 17110469) (.lf 18435360 20573800)) (.spT (.lf 17070439 17070439) (.lf 18399563 20538003))) (.lf 28591632 31883446)) (.spT (.spC (.spT (.lf 17030851 17030851) (.lf 18372637 20492993)) (.spT (.lf 16991699 16991699) (.lf 18345828 20448313))) (.lf 28458285 31795024))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16952976 16952976) (.lf 18320130 20409035)) (.spT (.lf 16914677 16914677) (.lf 18284383 20364352))) (.lf 28434677 31701326)) (.spT (.spC (.spT (.lf 16876797 16876797) (.lf 18257625 20324872)) (.spT (.lf 16839331 16839331) (.lf 18230868 20280276))) (.lf 28379195 31621887))) (.spC (.spT (.spC (.spT (.lf 16802272 16802272) (.lf 18203267 20247875)) (.spT (.lf 16765616 16765616) (.lf 18167749 20194597))) (.lf 28369393 31588244)) (.spT (.spC (.spT (.lf 16729357 16729357) (.lf 18141162 20161705)) (.spT (.lf 16693490 16693490) (.lf 18114575 20126256))) (.lf 28314038 31543047)))) (.spC (.spC (.spT (.spC (.spT (.lf 16658011 16658011) (.lf 18096816 20086837)) (.spT (.lf 16622915 16622915) (.lf 18061436 20051457))) (.lf 28349201 31463596)) (.spT (.spC (.spT (.lf 16588196 16588196) (.lf 18032708 20009520)) (.spT (.lf 16553850 16553850) (.lf 18015132 19974369))) (.lf 28307714 31387382))) (.spC (.spT (.spC (.spT (.lf 16519872 16519872) (.lf 17988726 19935240)) (.spT (.lf 16486258 16486258) (.lf 17962414 19900157))) (.lf 28252439 31308427)) (.spT (.spC (.spT (.lf 16453004 16453004) (.lf 17936114 19860905)) (.spT (.lf 16420104 16420104) (.lf 17918599 19834632))) (.lf 28211074 31243714)))))) = true) ∧
    (evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16387555 16387555) (.lf 17884887 19795530)) (.spT (.lf 16355353 16355353) (.lf 17867404 19760564))) (.lf 28157999 31168212)) (.spT (.spC (.spT (.lf 16323493 16323493) (.lf 17839967 19717519)) (.spT (.lf 16291971 16291971) (.lf 17822545 19691386))) (.lf 28175465 31140214))) (.spC (.spT (.spC (.spT (.lf 16260783 16260783) (.lf 17795009 19650938)) (.spT (.lf 16229925 16229925) (.lf 17768980 19616233))) (.lf 28134219 31120603)) (.spT (.spC (.spT (.lf 15185963 16742899) (.lf 17751628 19585934)) (.spT (.lf 15163729 16712408) (.lf 17725637 19551279))) (.lf 28137832 31056133)))) (.spC (.spC (.spT (.spC (.spT (.lf 15079804 16616166) (.lf 17708394 19521449)) (.spT (.lf 15065078 16593063) (.lf 17691101 19495509))) (.lf 28083009 30977947)) (.spT (.spC (.spT (.lf 15050366 16562900) (.lf 17673824 19462511)) (.spT (.lf 15035654 16531181) (.lf 17656548 19427958))) (.lf 28055584 30916459))) (.spC (.spT (.spC (.spT (.lf 15003587 16501180) (.lf 17618891 19391779)) (.spT (.lf 14988963 16469652) (.lf 17601718 19357434))) (.lf 28028159 30944277)) (.spT (.spC (.spT (.lf 14967028 16454904) (.lf 17575960 19338460)) (.spT (.lf 14952426 16423423) (.lf 17558812 19304165))) (.lf 28076274 30891199))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14938044 16396502) (.lf 17541923 19274474)) (.spT (.lf 14923456 16373617) (.lf 17524792 19248778))) (.lf 28049268 30841797)) (.spT (.spC (.spT (.lf 14905708 16344190) (.lf 17503951 19215932)) (.spT (.lf 14891209 16312929) (.lf 17486924 19181878))) (.lf 28021890 30780521))) (.spC (.spT (.spC (.spT (.lf 14879792 16296111) (.lf 17473517 19162860)) (.spT (.lf 14857963 16266138) (.lf 17447884 19128682))) (.lf 27980875 30727611)) (.spT (.spC (.spT (.lf 14854892 16241437) (.lf 17444277 19103389)) (.spT (.lf 14825964 16213039) (.lf 17410306 19069417))) (.spC (.lf 28042292 30766300) (.lf 28042292 30766300))))) (.spC (.spC (.spT (.spC (.spT (.lf 14811499 16194143) (.lf 17393320 19047735)) (.spT (.lf 14668455 16110656) (.lf 17384836 19030766))) (.spC (.lf 28014933 30716237) (.lf 28014933 30716237))) (.spT (.spC (.spT (.lf 14646982 16081933) (.lf 17359386 18997767)) (.spT (.lf 14639827 16057916) (.lf 17350906 18972326))) (.spC (.lf 28001254 30669052) (.lf 28001254 30669052)))) (.spC (.spT (.spC (.spT (.lf 14625537 16039140) (.lf 17333970 18950705)) (.spT (.lf 14611240 16016570) (.lf 17317025 18925289))) (.spC (.lf 27973922 30619071) (.lf 27973922 30619071))) (.spT (.spC (.spT (.lf 14596964 15989087) (.lf 17300106 18894964)) (.spT (.lf 14575530 15967950) (.lf 17274702 18869560))) (.spC (.lf 27960270 30583038) (.lf 27960270 30583038))))))) = true) :=
  ⟨c4_B3_sub_86, c4_B3_bot_s1_2, c4_B3_sub_88, c4_B3_sub_89⟩
