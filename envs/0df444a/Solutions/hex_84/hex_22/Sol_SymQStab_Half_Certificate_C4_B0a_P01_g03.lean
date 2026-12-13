-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P01_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:30:04.022277+00:00
-- url     : https://prove2.me/submissions/f0973ef7-bc83-44d4-ade3-7577f2fe05eb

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_30_p0 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30974958 30974958) (.lf 35105214 35415975)) (.spT (.lf 30908904 30908904) (.lf 35036716 35347477))) (.spC (.spT (.lf 30844556 30844556) (.lf 34985401 35296162)) (.spT (.lf 30781860 30781860) (.lf 34917137 35227898)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_30_p1 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30720765 30720765) (.lf 34865921 35176683)) (.spT (.lf 30661221 30661221) (.lf 34814873 35125634))) (.spC (.spT (.lf 30603181 30603181) (.lf 34763974 35074735)) (.spT (.lf 30546600 30546600) (.lf 34713075 35006870)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_30_p2 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30491432 30491432) (.lf 34662437 34955893)) (.spT (.lf 30437637 30437637) (.lf 34611712 34905167))) (.spC (.spT (.lf 30385173 30385173) (.lf 34561069 34854565)) (.spT (.lf 30334001 30334001) (.lf 34527334 34820831)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_30_p3 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30284085 30284085) (.lf 34476699 34770245)) (.spT (.lf 30235388 30235388) (.lf 34426245 34719791))) (.spC (.spT (.lf 30187875 30187875) (.lf 34392642 34686188)) (.spT (.lf 30141513 30141513) (.lf 34342287 34635833)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_30_p4 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30096270 30096270) (.lf 34310463 34603814)) (.spT (.lf 30052114 30052114) (.lf 34260253 34553603))) (.spC (.spT (.lf 30009016 30009016) (.lf 34226812 34520162)) (.spT (.lf 29966947 29966947) (.lf 34193404 34486754)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_30_p5 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29925879 29925879) (.lf 34159979 34436666)) (.spT (.lf 29885785 29885785) (.lf 34109989 34403339))) (.spC (.spT (.lf 29846638 29846638) (.lf 34076694 34370045)) (.spT (.lf 29808416 29808416) (.lf 34043433 34336783)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_30_p6 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29771091 29771091) (.lf 34026849 34303512)) (.spT (.lf 29734643 29734643) (.lf 33993636 34270299))) (.spC (.spT (.lf 29699047 29699047) (.lf 33960456 34237118)) (.spT (.lf 29664283 29664283) (.lf 33927307 34203969)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_30_p7 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29630328 29630328) (.lf 33894232 34170894)) (.spT (.lf 29597163 29597163) (.lf 33861148 34137810))) (.spC (.spT (.lf 29564768 29564768) (.lf 38390580 38390580)) (.spT (.lf 29533124 29533124) (.lf 38367124 38367124)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_30 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 30974958 30974958) (.lf 35105214 35415975)) (.spT (.lf 30908904 30908904) (.lf 35036716 35347477))) (.spC (.spT (.lf 30844556 30844556) (.lf 34985401 35296162)) (.spT (.lf 30781860 30781860) (.lf 34917137 35227898)))) (.spC (.spC (.spT (.lf 30720765 30720765) (.lf 34865921 35176683)) (.spT (.lf 30661221 30661221) (.lf 34814873 35125634))) (.spC (.spT (.lf 30603181 30603181) (.lf 34763974 35074735)) (.spT (.lf 30546600 30546600) (.lf 34713075 35006870))))) (.spC (.spC (.spC (.spT (.lf 30491432 30491432) (.lf 34662437 34955893)) (.spT (.lf 30437637 30437637) (.lf 34611712 34905167))) (.spC (.spT (.lf 30385173 30385173) (.lf 34561069 34854565)) (.spT (.lf 30334001 30334001) (.lf 34527334 34820831)))) (.spC (.spC (.spT (.lf 30284085 30284085) (.lf 34476699 34770245)) (.spT (.lf 30235388 30235388) (.lf 34426245 34719791))) (.spC (.spT (.lf 30187875 30187875) (.lf 34392642 34686188)) (.spT (.lf 30141513 30141513) (.lf 34342287 34635833)))))) (.spC (.spC (.spC (.spC (.spT (.lf 30096270 30096270) (.lf 34310463 34603814)) (.spT (.lf 30052114 30052114) (.lf 34260253 34553603))) (.spC (.spT (.lf 30009016 30009016) (.lf 34226812 34520162)) (.spT (.lf 29966947 29966947) (.lf 34193404 34486754)))) (.spC (.spC (.spT (.lf 29925879 29925879) (.lf 34159979 34436666)) (.spT (.lf 29885785 29885785) (.lf 34109989 34403339))) (.spC (.spT (.lf 29846638 29846638) (.lf 34076694 34370045)) (.spT (.lf 29808416 29808416) (.lf 34043433 34336783))))) (.spC (.spC (.spC (.spT (.lf 29771091 29771091) (.lf 34026849 34303512)) (.spT (.lf 29734643 29734643) (.lf 33993636 34270299))) (.spC (.spT (.lf 29699047 29699047) (.lf 33960456 34237118)) (.spT (.lf 29664283 29664283) (.lf 33927307 34203969)))) (.spC (.spC (.spT (.lf 29630328 29630328) (.lf 33894232 34170894)) (.spT (.lf 29597163 29597163) (.lf 33861148 34137810))) (.spC (.spT (.lf 29564768 29564768) (.lf 38390580 38390580)) (.spT (.lf 29533124 29533124) (.lf 38367124 38367124))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) c4_B0a_sub_30_p0 c4_B0a_sub_30_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) c4_B0a_sub_30_p2 c4_B0a_sub_30_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) c4_B0a_sub_30_p4 c4_B0a_sub_30_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) c4_B0a_sub_30_p6 c4_B0a_sub_30_p7)))

private theorem c4_B0a_sub_31_p0 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55089714 55089714) (.lf 62811297 63913720)) (.spT (.lf 54804559 54804559) (.lf 62566418 63638232))) (.spC (.spT (.lf 54541531 54541531) (.lf 62322657 63394366)) (.spT (.lf 54298627 54298627) (.lf 62109951 63151274)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_31_p1 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54074078 54074078) (.lf 61898759 62940126)) (.spT (.lf 53866311 53866311) (.lf 61747860 62728867))) (.spC (.spT (.lf 53673923 53673923) (.lf 61567369 62548552)) (.spT (.lf 53495660 53495660) (.lf 61417204 62398388)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_31_p2 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53330397 53330397) (.lf 61239899 62251452)) (.spT (.lf 53177125 53177125) (.lf 61150280 62131959))) (.spC (.spT (.lf 53034930 53034930) (.lf 61001220 61982914)) (.spT (.lf 52902989 52902989) (.lf 60911906 61863829)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_31_p3 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52780556 52780556) (.lf 60793183 61774863)) (.spT (.lf 52666952 52666952) (.lf 60704217 61656242))) (.spC (.spT (.lf 52561560 52561560) (.lf 60615368 61567392)) (.spT (.lf 52463819 52463819) (.lf 60556173 61508197)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_31_p4 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52373212 52373212) (.lf 60473997 61426541)) (.spT (.lf 52289271 52289271) (.lf 69470284 69470284))) (.spC (.spT (.lf 52211563 52211563) (.lf 69428171 69428171)) (.spT (.lf 52139691 52139691) (.lf 69391675 69391675)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_31_p5 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52073291 52073291) (.lf 69360432 69360432)) (.spT (.lf 52012026 52012026) (.lf 69334105 69334105))) (.spC (.spT (.lf 51955587 51955587) (.lf 69312387 69312387)) (.spT (.lf 51903685 51903685) (.lf 69294991 69294991)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_31_p6 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.lf 51856055 51856055) (.lf 69281653 69281653)) (.spT (.lf 51812451 51812451) (.lf 69272129 69272129))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_31_p7 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.lf 51406421 52065434) (.lf 69266192 69266192)) (.spT (.spC (.lf 51381332 52040460) (.lf 51381332 52040460)) (.lf 69263631 69263631))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_31_p8 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 51356256 52015498) (.lf 51356256 52015498)) (.lf 69264252 69264252)) (.spT (.spC (.lf 51356256 52015498) (.lf 51356256 52015498)) (.lf 69267872 69267872))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_31_p9 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.lf 51356256 51986185) (.spT (.lf 47232361 47232361) (.lf 51331180 51961109))) (.lf 69274322 69274322)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_31_p10 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 47216392 47216392) (.lf 51306115 51940408)) (.spT (.lf 47201124 47201124) (.lf 51306115 51940408))) (.lf 69283444 69283444)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_31 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 55089714 55089714) (.lf 62811297 63913720)) (.spT (.lf 54804559 54804559) (.lf 62566418 63638232))) (.spC (.spT (.lf 54541531 54541531) (.lf 62322657 63394366)) (.spT (.lf 54298627 54298627) (.lf 62109951 63151274)))) (.spC (.spC (.spT (.lf 54074078 54074078) (.lf 61898759 62940126)) (.spT (.lf 53866311 53866311) (.lf 61747860 62728867))) (.spC (.spT (.lf 53673923 53673923) (.lf 61567369 62548552)) (.spT (.lf 53495660 53495660) (.lf 61417204 62398388))))) (.spC (.spC (.spC (.spT (.lf 53330397 53330397) (.lf 61239899 62251452)) (.spT (.lf 53177125 53177125) (.lf 61150280 62131959))) (.spC (.spT (.lf 53034930 53034930) (.lf 61001220 61982914)) (.spT (.lf 52902989 52902989) (.lf 60911906 61863829)))) (.spC (.spC (.spT (.lf 52780556 52780556) (.lf 60793183 61774863)) (.spT (.lf 52666952 52666952) (.lf 60704217 61656242))) (.spC (.spT (.lf 52561560 52561560) (.lf 60615368 61567392)) (.spT (.lf 52463819 52463819) (.lf 60556173 61508197)))))) (.spC (.spC (.spC (.spC (.spT (.lf 52373212 52373212) (.lf 60473997 61426541)) (.spT (.lf 52289271 52289271) (.lf 69470284 69470284))) (.spC (.spT (.lf 52211563 52211563) (.lf 69428171 69428171)) (.spT (.lf 52139691 52139691) (.lf 69391675 69391675)))) (.spC (.spC (.spT (.lf 52073291 52073291) (.lf 69360432 69360432)) (.spT (.lf 52012026 52012026) (.lf 69334105 69334105))) (.spC (.spT (.lf 51955587 51955587) (.lf 69312387 69312387)) (.spT (.lf 51903685 51903685) (.lf 69294991 69294991))))) (.spC (.spC (.spC (.spT (.lf 51856055 51856055) (.lf 69281653 69281653)) (.spT (.lf 51812451 51812451) (.lf 69272129 69272129))) (.spC (.spT (.lf 51406421 52065434) (.lf 69266192 69266192)) (.spT (.spC (.lf 51381332 52040460) (.lf 51381332 52040460)) (.lf 69263631 69263631)))) (.spC (.spC (.spT (.spC (.lf 51356256 52015498) (.lf 51356256 52015498)) (.lf 69264252 69264252)) (.spT (.spC (.lf 51356256 52015498) (.lf 51356256 52015498)) (.lf 69267872 69267872))) (.spC (.spT (.spC (.lf 51356256 51986185) (.spT (.lf 47232361 47232361) (.lf 51331180 51961109))) (.lf 69274322 69274322)) (.spT (.spC (.spT (.lf 47216392 47216392) (.lf 51306115 51940408)) (.spT (.lf 47201124 47201124) (.lf 51306115 51940408))) (.lf 69283444 69283444))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) c4_B0a_sub_31_p0 c4_B0a_sub_31_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) c4_B0a_sub_31_p2 c4_B0a_sub_31_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) c4_B0a_sub_31_p4 c4_B0a_sub_31_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) c4_B0a_sub_31_p6 c4_B0a_sub_31_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) c4_B0a_sub_31_p8 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) c4_B0a_sub_31_p9 c4_B0a_sub_31_p10)))))

private theorem c4_B0a_sub_32_p0 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 95179396 97708682) (.lf 95179396 97708682)) (.lf 111259933 114658437)) (.spT (.spC (.lf 94947364 97478769) (.lf 94947364 97478769)) (.lf 110988699 114387204))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_32_p1 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 94375569 96854022) (.lf 94375569 96854022)) (.lf 110826356 114170641)) (.spT (.spC (.lf 94329487 96754249) (.lf 94329487 96754249)) (.lf 129157942 129157942))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_32_p2 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 94237638 96663427) (.lf 94237638 96663427)) (.lf 129166212 129166212)) (.spT (.spC (.lf 94237638 96609392) (.lf 94237638 96609392)) (.lf 129217287 129217287))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_32_p3 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 94283652 96438737) (.lf 94283652 96438737)) (.lf 129304275 129304275)) (.spT (.spC (.lf 93896984 96213832) (.lf 93896984 96213832)) (.lf 129421562 129421562))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_32_p4 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 93941938 96258318) (.lf 93941938 96258318)) (.lf 129564535 129564535)) (.spT (.spC (.spT (.lf 86644779 86644779) (.lf 94125598 96395217)) (.spT (.lf 86643659 86643659) (.lf 94125598 96441131))) (.lf 129729377 129729377))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_32_p5 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 86647572 86647572) (.lf 94171558 96440391)) (.spT (.lf 86656185 86656185) (.lf 94217517 96486351))) (.lf 129912903 129912903)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_32_p6 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 86669188 86669188) (.lf 94217585 96476833)) (.spT (.lf 86686297 86686297) (.lf 94263612 96522860))) (.lf 130112446 130112446)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_32_p7 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 86707251 86707251) (.lf 94309348 96567325)) (.spT (.lf 86731806 86731806) (.lf 94355442 96613419))) (.lf 130325753 130325753)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_32_p8 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 86759738 86759738) (.lf 94447631 96612008)) (.spT (.lf 86790839 86790839) (.lf 94447631 96658170))) (.lf 130550913 130550913)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_32_p9 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 86824915 86824915) (.lf 94493568 96740657)) (.spT (.lf 86861787 86861787) (.lf 94586027 96786887))) (.lf 130786299 130786299)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_32_p10 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 86901288 86901288) (.lf 94632054 96793605)) (.spT (.lf 86943262 86943262) (.lf 94724649 96886200))) (.lf 131030517 131030517)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_32 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 95179396 97708682) (.lf 95179396 97708682)) (.lf 111259933 114658437)) (.spT (.spC (.lf 94947364 97478769) (.lf 94947364 97478769)) (.lf 110988699 114387204))) (.spC (.spT (.spC (.lf 94375569 96854022) (.lf 94375569 96854022)) (.lf 110826356 114170641)) (.spT (.spC (.lf 94329487 96754249) (.lf 94329487 96754249)) (.lf 129157942 129157942)))) (.spC (.spC (.spT (.spC (.lf 94237638 96663427) (.lf 94237638 96663427)) (.lf 129166212 129166212)) (.spT (.spC (.lf 94237638 96609392) (.lf 94237638 96609392)) (.lf 129217287 129217287))) (.spC (.spT (.spC (.lf 94283652 96438737) (.lf 94283652 96438737)) (.lf 129304275 129304275)) (.spT (.spC (.lf 93896984 96213832) (.lf 93896984 96213832)) (.lf 129421562 129421562))))) (.spC (.spC (.spC (.spT (.spC (.lf 93941938 96258318) (.lf 93941938 96258318)) (.lf 129564535 129564535)) (.spT (.spC (.spT (.lf 86644779 86644779) (.lf 94125598 96395217)) (.spT (.lf 86643659 86643659) (.lf 94125598 96441131))) (.lf 129729377 129729377))) (.spC (.spT (.spC (.spT (.lf 86647572 86647572) (.lf 94171558 96440391)) (.spT (.lf 86656185 86656185) (.lf 94217517 96486351))) (.lf 129912903 129912903)) (.spT (.spC (.spT (.lf 86669188 86669188) (.lf 94217585 96476833)) (.spT (.lf 86686297 86686297) (.lf 94263612 96522860))) (.lf 130112446 130112446)))) (.spC (.spC (.spT (.spC (.spT (.lf 86707251 86707251) (.lf 94309348 96567325)) (.spT (.lf 86731806 86731806) (.lf 94355442 96613419))) (.lf 130325753 130325753)) (.spT (.spC (.spT (.lf 86759738 86759738) (.lf 94447631 96612008)) (.spT (.lf 86790839 86790839) (.lf 94447631 96658170))) (.lf 130550913 130550913))) (.spC (.spT (.spC (.spT (.lf 86824915 86824915) (.lf 94493568 96740657)) (.spT (.lf 86861787 86861787) (.lf 94586027 96786887))) (.lf 130786299 130786299)) (.spT (.spC (.spT (.lf 86901288 86901288) (.lf 94632054 96793605)) (.spT (.lf 86943262 86943262) (.lf 94724649 96886200))) (.lf 131030517 131030517)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) c4_B0a_sub_32_p0 c4_B0a_sub_32_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) c4_B0a_sub_32_p2 c4_B0a_sub_32_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) c4_B0a_sub_32_p4 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) c4_B0a_sub_32_p5 c4_B0a_sub_32_p6)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) c4_B0a_sub_32_p7 c4_B0a_sub_32_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) c4_B0a_sub_32_p9 c4_B0a_sub_32_p10))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 30974958 30974958) (.lf 35105214 35415975)) (.spT (.lf 30908904 30908904) (.lf 35036716 35347477))) (.spC (.spT (.lf 30844556 30844556) (.lf 34985401 35296162)) (.spT (.lf 30781860 30781860) (.lf 34917137 35227898)))) (.spC (.spC (.spT (.lf 30720765 30720765) (.lf 34865921 35176683)) (.spT (.lf 30661221 30661221) (.lf 34814873 35125634))) (.spC (.spT (.lf 30603181 30603181) (.lf 34763974 35074735)) (.spT (.lf 30546600 30546600) (.lf 34713075 35006870))))) (.spC (.spC (.spC (.spT (.lf 30491432 30491432) (.lf 34662437 34955893)) (.spT (.lf 30437637 30437637) (.lf 34611712 34905167))) (.spC (.spT (.lf 30385173 30385173) (.lf 34561069 34854565)) (.spT (.lf 30334001 30334001) (.lf 34527334 34820831)))) (.spC (.spC (.spT (.lf 30284085 30284085) (.lf 34476699 34770245)) (.spT (.lf 30235388 30235388) (.lf 34426245 34719791))) (.spC (.spT (.lf 30187875 30187875) (.lf 34392642 34686188)) (.spT (.lf 30141513 30141513) (.lf 34342287 34635833)))))) (.spC (.spC (.spC (.spC (.spT (.lf 30096270 30096270) (.lf 34310463 34603814)) (.spT (.lf 30052114 30052114) (.lf 34260253 34553603))) (.spC (.spT (.lf 30009016 30009016) (.lf 34226812 34520162)) (.spT (.lf 29966947 29966947) (.lf 34193404 34486754)))) (.spC (.spC (.spT (.lf 29925879 29925879) (.lf 34159979 34436666)) (.spT (.lf 29885785 29885785) (.lf 34109989 34403339))) (.spC (.spT (.lf 29846638 29846638) (.lf 34076694 34370045)) (.spT (.lf 29808416 29808416) (.lf 34043433 34336783))))) (.spC (.spC (.spC (.spT (.lf 29771091 29771091) (.lf 34026849 34303512)) (.spT (.lf 29734643 29734643) (.lf 33993636 34270299))) (.spC (.spT (.lf 29699047 29699047) (.lf 33960456 34237118)) (.spT (.lf 29664283 29664283) (.lf 33927307 34203969)))) (.spC (.spC (.spT (.lf 29630328 29630328) (.lf 33894232 34170894)) (.spT (.lf 29597163 29597163) (.lf 33861148 34137810))) (.spC (.spT (.lf 29564768 29564768) (.lf 38390580 38390580)) (.spT (.lf 29533124 29533124) (.lf 38367124 38367124))))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 55089714 55089714) (.lf 62811297 63913720)) (.spT (.lf 54804559 54804559) (.lf 62566418 63638232))) (.spC (.spT (.lf 54541531 54541531) (.lf 62322657 63394366)) (.spT (.lf 54298627 54298627) (.lf 62109951 63151274)))) (.spC (.spC (.spT (.lf 54074078 54074078) (.lf 61898759 62940126)) (.spT (.lf 53866311 53866311) (.lf 61747860 62728867))) (.spC (.spT (.lf 53673923 53673923) (.lf 61567369 62548552)) (.spT (.lf 53495660 53495660) (.lf 61417204 62398388))))) (.spC (.spC (.spC (.spT (.lf 53330397 53330397) (.lf 61239899 62251452)) (.spT (.lf 53177125 53177125) (.lf 61150280 62131959))) (.spC (.spT (.lf 53034930 53034930) (.lf 61001220 61982914)) (.spT (.lf 52902989 52902989) (.lf 60911906 61863829)))) (.spC (.spC (.spT (.lf 52780556 52780556) (.lf 60793183 61774863)) (.spT (.lf 52666952 52666952) (.lf 60704217 61656242))) (.spC (.spT (.lf 52561560 52561560) (.lf 60615368 61567392)) (.spT (.lf 52463819 52463819) (.lf 60556173 61508197)))))) (.spC (.spC (.spC (.spC (.spT (.lf 52373212 52373212) (.lf 60473997 61426541)) (.spT (.lf 52289271 52289271) (.lf 69470284 69470284))) (.spC (.spT (.lf 52211563 52211563) (.lf 69428171 69428171)) (.spT (.lf 52139691 52139691) (.lf 69391675 69391675)))) (.spC (.spC (.spT (.lf 52073291 52073291) (.lf 69360432 69360432)) (.spT (.lf 52012026 52012026) (.lf 69334105 69334105))) (.spC (.spT (.lf 51955587 51955587) (.lf 69312387 69312387)) (.spT (.lf 51903685 51903685) (.lf 69294991 69294991))))) (.spC (.spC (.spC (.spT (.lf 51856055 51856055) (.lf 69281653 69281653)) (.spT (.lf 51812451 51812451) (.lf 69272129 69272129))) (.spC (.spT (.lf 51406421 52065434) (.lf 69266192 69266192)) (.spT (.spC (.lf 51381332 52040460) (.lf 51381332 52040460)) (.lf 69263631 69263631)))) (.spC (.spC (.spT (.spC (.lf 51356256 52015498) (.lf 51356256 52015498)) (.lf 69264252 69264252)) (.spT (.spC (.lf 51356256 52015498) (.lf 51356256 52015498)) (.lf 69267872 69267872))) (.spC (.spT (.spC (.lf 51356256 51986185) (.spT (.lf 47232361 47232361) (.lf 51331180 51961109))) (.lf 69274322 69274322)) (.spT (.spC (.spT (.lf 47216392 47216392) (.lf 51306115 51940408)) (.spT (.lf 47201124 47201124) (.lf 51306115 51940408))) (.lf 69283444 69283444))))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 95179396 97708682) (.lf 95179396 97708682)) (.lf 111259933 114658437)) (.spT (.spC (.lf 94947364 97478769) (.lf 94947364 97478769)) (.lf 110988699 114387204))) (.spC (.spT (.spC (.lf 94375569 96854022) (.lf 94375569 96854022)) (.lf 110826356 114170641)) (.spT (.spC (.lf 94329487 96754249) (.lf 94329487 96754249)) (.lf 129157942 129157942)))) (.spC (.spC (.spT (.spC (.lf 94237638 96663427) (.lf 94237638 96663427)) (.lf 129166212 129166212)) (.spT (.spC (.lf 94237638 96609392) (.lf 94237638 96609392)) (.lf 129217287 129217287))) (.spC (.spT (.spC (.lf 94283652 96438737) (.lf 94283652 96438737)) (.lf 129304275 129304275)) (.spT (.spC (.lf 93896984 96213832) (.lf 93896984 96213832)) (.lf 129421562 129421562))))) (.spC (.spC (.spC (.spT (.spC (.lf 93941938 96258318) (.lf 93941938 96258318)) (.lf 129564535 129564535)) (.spT (.spC (.spT (.lf 86644779 86644779) (.lf 94125598 96395217)) (.spT (.lf 86643659 86643659) (.lf 94125598 96441131))) (.lf 129729377 129729377))) (.spC (.spT (.spC (.spT (.lf 86647572 86647572) (.lf 94171558 96440391)) (.spT (.lf 86656185 86656185) (.lf 94217517 96486351))) (.lf 129912903 129912903)) (.spT (.spC (.spT (.lf 86669188 86669188) (.lf 94217585 96476833)) (.spT (.lf 86686297 86686297) (.lf 94263612 96522860))) (.lf 130112446 130112446)))) (.spC (.spC (.spT (.spC (.spT (.lf 86707251 86707251) (.lf 94309348 96567325)) (.spT (.lf 86731806 86731806) (.lf 94355442 96613419))) (.lf 130325753 130325753)) (.spT (.spC (.spT (.lf 86759738 86759738) (.lf 94447631 96612008)) (.spT (.lf 86790839 86790839) (.lf 94447631 96658170))) (.lf 130550913 130550913))) (.spC (.spT (.spC (.spT (.lf 86824915 86824915) (.lf 94493568 96740657)) (.spT (.lf 86861787 86861787) (.lf 94586027 96786887))) (.lf 130786299 130786299)) (.spT (.spC (.spT (.lf 86901288 86901288) (.lf 94632054 96793605)) (.spT (.lf 86943262 86943262) (.lf 94724649 96886200))) (.lf 131030517 131030517)))))) = true) :=
  ⟨c4_B0a_sub_30, c4_B0a_sub_31, c4_B0a_sub_32⟩
