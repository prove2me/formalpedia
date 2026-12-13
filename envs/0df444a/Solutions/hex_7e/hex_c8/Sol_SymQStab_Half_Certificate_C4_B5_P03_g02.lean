-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P03_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:43:57.404367+00:00
-- url     : https://prove2.me/submissions/17e9ddd4-94ec-4a14-bd73-922da1008b6b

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

private theorem c4_B5_sub_73_p0 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 381978404 502224365) (.lf 381978404 502224365)) (.lf 454820797 599939771)) (.spT (.spC (.lf 386383507 497113472) (.lf 386383507 497113472)) (.lf 457936008 593709349))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_73_p1 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 390531718 495173879) (.lf 462852406 590998791)) (.spT (.lf 394462731 493303577) (.lf 469685857 590543227))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_73 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 381978404 502224365) (.lf 381978404 502224365)) (.lf 454820797 599939771)) (.spT (.spC (.lf 386383507 497113472) (.lf 386383507 497113472)) (.lf 457936008 593709349))) (.spC (.spT (.lf 390531718 495173879) (.lf 462852406 590998791)) (.spT (.lf 394462731 493303577) (.lf 469685857 590543227)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B5_sub_73_p0 c4_B5_sub_73_p1)

theorem c4_B5_sub_74 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 733906038 983476761) (.lf 733906038 983476761)) (.lf 1000010537 1369921511)) (.spT (.spC (.lf 752761332 973461247) (.lf 752761332 973461247)) (.lf 1023964029 1352449631))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_75 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1247391822 1743321708) (.lf 1364667976 1935228142)) (.spT (.lf 1280737940 1724885812) (.lf 1401149200 1905502701))) (.spC (.lf 1823815492 2620682073) (.lf 1823815492 2620682073))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_bot_s1_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B5_sub_77_p0 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 18727803 18727803) (.lf 18708476 22625976)) (.spT (.lf 18703332 18703332) (.lf 18708476 22589507))) (.lf 28655061 34718080)) (.spT (.spT (.lf 16212752 19577507) (.lf 18653773 22637892)) (.lf 28627077 34642795))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_77_p1 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16176319 19517548) (.lf 18653773 22505066)) (.spT (.lf 16144786 19468829) (.lf 18617411 22450523))) (.lf 28571274 34561813)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_77_p2 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16113284 19419138) (.lf 18581084 22395014)) (.spT (.lf 16081813 19370513) (.lf 18544793 22340578))) (.lf 28515525 34446381)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_77_p3 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16066138 19245651) (.lf 18526718 22285190)) (.spT (.lf 16034729 19197263) (.lf 18490498 22230860))) (.lf 28459885 34331152)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_77_p4 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16019146 19139258) (.lf 18472528 22169907)) (.spT (.lf 15979998 19101521) (.lf 18427385 22124764))) (.lf 28376641 34198692)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_77_p5 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15956571 19047366) (.lf 18400370 22066177)) (.spT (.lf 15925283 18999167) (.lf 18364291 22012058))) (.lf 28348929 34101255)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_77_p6 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15899126 18951976) (.lf 18334127 21959918)) (.spT (.lf 15740579 18919264) (.lf 18316310 21924284))) (.lf 28462263 33983828)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_77_p7 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15717533 18870513) (.lf 18289493 21871133)) (.spT (.lf 15686954 18822977) (.lf 18253910 21817759))) (.lf 28420591 33895229)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_77_p8 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15664359 18782179) (.lf 18227618 21772647)) (.spT (.lf 15712567 18742156) (.lf 18200983 21728255))) (.lf 28365832 33782455)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_77_p9 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15626180 18624107) (.lf 18183191 21678315)) (.spT (.lf 15595719 18576894) (.lf 18147746 21625148))) (.lf 28310484 33691272)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_77_p10 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15580508 18542839) (.lf 18130045 21588120)) (.spT (.lf 15550107 18495717) (.lf 18094670 21535056))) (.lf 28255277 33577651)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_77_p11 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15542517 18453371) (.lf 18085839 21491227)) (.spT (.lf 15512161 18415150) (.lf 18050515 21447072))) (.lf 28213908 33489697)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_77_p12 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15489464 18384680) (.lf 18024103 21412166)) (.spT (.lf 15474308 18334734) (.lf 18006467 21359258))) (.lf 28172626 33401899)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_77_p13 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15457242 18298195) (.lf 17986609 21319384)) (.spT (.lf 15427111 18251492) (.lf 17951548 21266791))) (.lf 28235349 33407361)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_77_p14 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15409372 18220037) (.lf 17930905 21231869)) (.spT (.lf 15269287 18115177) (.lf 17930905 21197051))) (.lf 28270234 33406667)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_77_p15 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15304564 18067054) (.lf 17890267 21141944)) (.spT (.lf 15219796 18035099) (.lf 17872787 21106985))) (.lf 28242654 33321992)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_77 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18727803 18727803) (.lf 18708476 22625976)) (.spT (.lf 18703332 18703332) (.lf 18708476 22589507))) (.lf 28655061 34718080)) (.spT (.spT (.lf 16212752 19577507) (.lf 18653773 22637892)) (.lf 28627077 34642795))) (.spT (.spC (.spT (.lf 16176319 19517548) (.lf 18653773 22505066)) (.spT (.lf 16144786 19468829) (.lf 18617411 22450523))) (.lf 28571274 34561813))) (.spC (.spT (.spC (.spT (.lf 16113284 19419138) (.lf 18581084 22395014)) (.spT (.lf 16081813 19370513) (.lf 18544793 22340578))) (.lf 28515525 34446381)) (.spT (.spC (.spT (.lf 16066138 19245651) (.lf 18526718 22285190)) (.spT (.lf 16034729 19197263) (.lf 18490498 22230860))) (.lf 28459885 34331152)))) (.spC (.spC (.spT (.spC (.spT (.lf 16019146 19139258) (.lf 18472528 22169907)) (.spT (.lf 15979998 19101521) (.lf 18427385 22124764))) (.lf 28376641 34198692)) (.spT (.spC (.spT (.lf 15956571 19047366) (.lf 18400370 22066177)) (.spT (.lf 15925283 18999167) (.lf 18364291 22012058))) (.lf 28348929 34101255))) (.spC (.spT (.spC (.spT (.lf 15899126 18951976) (.lf 18334127 21959918)) (.spT (.lf 15740579 18919264) (.lf 18316310 21924284))) (.lf 28462263 33983828)) (.spT (.spC (.spT (.lf 15717533 18870513) (.lf 18289493 21871133)) (.spT (.lf 15686954 18822977) (.lf 18253910 21817759))) (.lf 28420591 33895229))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15664359 18782179) (.lf 18227618 21772647)) (.spT (.lf 15712567 18742156) (.lf 18200983 21728255))) (.lf 28365832 33782455)) (.spT (.spC (.spT (.lf 15626180 18624107) (.lf 18183191 21678315)) (.spT (.lf 15595719 18576894) (.lf 18147746 21625148))) (.lf 28310484 33691272))) (.spC (.spT (.spC (.spT (.lf 15580508 18542839) (.lf 18130045 21588120)) (.spT (.lf 15550107 18495717) (.lf 18094670 21535056))) (.lf 28255277 33577651)) (.spT (.spC (.spT (.lf 15542517 18453371) (.lf 18085839 21491227)) (.spT (.lf 15512161 18415150) (.lf 18050515 21447072))) (.lf 28213908 33489697)))) (.spC (.spC (.spT (.spC (.spT (.lf 15489464 18384680) (.lf 18024103 21412166)) (.spT (.lf 15474308 18334734) (.lf 18006467 21359258))) (.lf 28172626 33401899)) (.spT (.spC (.spT (.lf 15457242 18298195) (.lf 17986609 21319384)) (.spT (.lf 15427111 18251492) (.lf 17951548 21266791))) (.lf 28235349 33407361))) (.spC (.spT (.spC (.spT (.lf 15409372 18220037) (.lf 17930905 21231869)) (.spT (.lf 15269287 18115177) (.lf 17930905 21197051))) (.lf 28270234 33406667)) (.spT (.spC (.spT (.lf 15304564 18067054) (.lf 17890267 21141944)) (.spT (.lf 15219796 18035099) (.lf 17872787 21106985))) (.lf 28242654 33321992)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) c4_B5_sub_77_p0 c4_B5_sub_77_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) c4_B5_sub_77_p2 c4_B5_sub_77_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) c4_B5_sub_77_p4 c4_B5_sub_77_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) c4_B5_sub_77_p6 c4_B5_sub_77_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) c4_B5_sub_77_p8 c4_B5_sub_77_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) c4_B5_sub_77_p10 c4_B5_sub_77_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) c4_B5_sub_77_p12 c4_B5_sub_77_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) c4_B5_sub_77_p14 c4_B5_sub_77_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 381978404 502224365) (.lf 381978404 502224365)) (.lf 454820797 599939771)) (.spT (.spC (.lf 386383507 497113472) (.lf 386383507 497113472)) (.lf 457936008 593709349))) (.spC (.spT (.lf 390531718 495173879) (.lf 462852406 590998791)) (.spT (.lf 394462731 493303577) (.lf 469685857 590543227)))) = true) ∧
    (evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 733906038 983476761) (.lf 733906038 983476761)) (.lf 1000010537 1369921511)) (.spT (.spC (.lf 752761332 973461247) (.lf 752761332 973461247)) (.lf 1023964029 1352449631))) = true) ∧
    (evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1247391822 1743321708) (.lf 1364667976 1935228142)) (.spT (.lf 1280737940 1724885812) (.lf 1401149200 1905502701))) (.spC (.lf 1823815492 2620682073) (.lf 1823815492 2620682073))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18727803 18727803) (.lf 18708476 22625976)) (.spT (.lf 18703332 18703332) (.lf 18708476 22589507))) (.lf 28655061 34718080)) (.spT (.spT (.lf 16212752 19577507) (.lf 18653773 22637892)) (.lf 28627077 34642795))) (.spT (.spC (.spT (.lf 16176319 19517548) (.lf 18653773 22505066)) (.spT (.lf 16144786 19468829) (.lf 18617411 22450523))) (.lf 28571274 34561813))) (.spC (.spT (.spC (.spT (.lf 16113284 19419138) (.lf 18581084 22395014)) (.spT (.lf 16081813 19370513) (.lf 18544793 22340578))) (.lf 28515525 34446381)) (.spT (.spC (.spT (.lf 16066138 19245651) (.lf 18526718 22285190)) (.spT (.lf 16034729 19197263) (.lf 18490498 22230860))) (.lf 28459885 34331152)))) (.spC (.spC (.spT (.spC (.spT (.lf 16019146 19139258) (.lf 18472528 22169907)) (.spT (.lf 15979998 19101521) (.lf 18427385 22124764))) (.lf 28376641 34198692)) (.spT (.spC (.spT (.lf 15956571 19047366) (.lf 18400370 22066177)) (.spT (.lf 15925283 18999167) (.lf 18364291 22012058))) (.lf 28348929 34101255))) (.spC (.spT (.spC (.spT (.lf 15899126 18951976) (.lf 18334127 21959918)) (.spT (.lf 15740579 18919264) (.lf 18316310 21924284))) (.lf 28462263 33983828)) (.spT (.spC (.spT (.lf 15717533 18870513) (.lf 18289493 21871133)) (.spT (.lf 15686954 18822977) (.lf 18253910 21817759))) (.lf 28420591 33895229))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15664359 18782179) (.lf 18227618 21772647)) (.spT (.lf 15712567 18742156) (.lf 18200983 21728255))) (.lf 28365832 33782455)) (.spT (.spC (.spT (.lf 15626180 18624107) (.lf 18183191 21678315)) (.spT (.lf 15595719 18576894) (.lf 18147746 21625148))) (.lf 28310484 33691272))) (.spC (.spT (.spC (.spT (.lf 15580508 18542839) (.lf 18130045 21588120)) (.spT (.lf 15550107 18495717) (.lf 18094670 21535056))) (.lf 28255277 33577651)) (.spT (.spC (.spT (.lf 15542517 18453371) (.lf 18085839 21491227)) (.spT (.lf 15512161 18415150) (.lf 18050515 21447072))) (.lf 28213908 33489697)))) (.spC (.spC (.spT (.spC (.spT (.lf 15489464 18384680) (.lf 18024103 21412166)) (.spT (.lf 15474308 18334734) (.lf 18006467 21359258))) (.lf 28172626 33401899)) (.spT (.spC (.spT (.lf 15457242 18298195) (.lf 17986609 21319384)) (.spT (.lf 15427111 18251492) (.lf 17951548 21266791))) (.lf 28235349 33407361))) (.spC (.spT (.spC (.spT (.lf 15409372 18220037) (.lf 17930905 21231869)) (.spT (.lf 15269287 18115177) (.lf 17930905 21197051))) (.lf 28270234 33406667)) (.spT (.spC (.spT (.lf 15304564 18067054) (.lf 17890267 21141944)) (.spT (.lf 15219796 18035099) (.lf 17872787 21106985))) (.lf 28242654 33321992)))))) = true) :=
  ⟨c4_B5_sub_73, c4_B5_sub_74, c4_B5_sub_75, c4_B5_bot_s1_2, c4_B5_sub_77⟩
