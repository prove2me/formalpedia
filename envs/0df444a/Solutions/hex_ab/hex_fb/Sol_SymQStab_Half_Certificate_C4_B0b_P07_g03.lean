-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P07_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:22:32.490569+00:00
-- url     : https://prove2.me/submissions/8f59032b-5e2f-426c-999d-23e3f23f41d0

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_122_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217608622042866154796818104320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15215183 15215183) (.lf 16306545 16590091)) (.spT (.lf 15196010 15196010) (.lf 16290636 16574182))) (.lf 21383073 21383073)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_122_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217608622042866154796818104320, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15176912 15176912) (.lf 16266632 16546734)) (.spT (.lf 15157886 15157886) (.lf 16250755 16530856))) (.lf 21344160 21344160)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_122_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26325062 26325062) (.lf 31267051 31267051)) (.spT (.lf 26285575 26285575) (.lf 28482593 29024185))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_122_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15138934 15138934) (.lf 16227078 16508749)) (.spT (.lf 15120054 15120054) (.lf 16211231 16484979))) (.lf 21305577 21305577)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_122_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15101246 15101246) (.lf 16195229 16476987)) (.spT (.lf 15082510 15082510) (.lf 16179413 16453264))) (.lf 21267322 21267322)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_122_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26246451 26246451) (.lf 31187324 31187324)) (.spT (.lf 26207684 26207684) (.lf 31148046 31148046))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_122_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217763364547776827331180494848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15063846 15063846) (.lf 16158990 16434502)) (.spT (.lf 15045252 15045252) (.lf 16135366 16418753))) (.lf 21229391 21229391)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_122_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217763364547776827331180494848, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15026729 15026729) (.lf 16119416 16395014)) (.spT (.lf 15008276 15008276) (.lf 16103697 16379296))) (.lf 21191780 21191780)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_122_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26169271 26169271) (.lf 31109152 31109152)) (.spT (.lf 26131209 26131209) (.lf 31070638 31070638))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_122_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217840735800232163598361690112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14989892 14989892) (.lf 16086854 16360866)) (.spT (.lf 14971578 14971578) (.lf 16063336 16337348))) (.lf 21154485 21154485)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_122_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217840735800232163598361690112, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14953334 14953334) (.lf 16047695 16319393)) (.spT (.lf 14935157 14935157) (.lf 16032031 16303729))) (.lf 21117505 21117505)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_122_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26093492 26093492) (.lf 31032500 31032500)) (.spT (.lf 26056119 26056119) (.lf 30994733 30994733))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_122 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15215183 15215183) (.lf 16306545 16590091)) (.spT (.lf 15196010 15196010) (.lf 16290636 16574182))) (.lf 21383073 21383073)) (.spT (.spC (.spT (.lf 15176912 15176912) (.lf 16266632 16546734)) (.spT (.lf 15157886 15157886) (.lf 16250755 16530856))) (.lf 21344160 21344160))) (.spC (.spT (.lf 26325062 26325062) (.lf 31267051 31267051)) (.spT (.lf 26285575 26285575) (.lf 28482593 29024185)))) (.spT (.spC (.spT (.spC (.spT (.lf 15138934 15138934) (.lf 16227078 16508749)) (.spT (.lf 15120054 15120054) (.lf 16211231 16484979))) (.lf 21305577 21305577)) (.spT (.spC (.spT (.lf 15101246 15101246) (.lf 16195229 16476987)) (.spT (.lf 15082510 15082510) (.lf 16179413 16453264))) (.lf 21267322 21267322))) (.spC (.spT (.lf 26246451 26246451) (.lf 31187324 31187324)) (.spT (.lf 26207684 26207684) (.lf 31148046 31148046))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15063846 15063846) (.lf 16158990 16434502)) (.spT (.lf 15045252 15045252) (.lf 16135366 16418753))) (.lf 21229391 21229391)) (.spT (.spC (.spT (.lf 15026729 15026729) (.lf 16119416 16395014)) (.spT (.lf 15008276 15008276) (.lf 16103697 16379296))) (.lf 21191780 21191780))) (.spC (.spT (.lf 26169271 26169271) (.lf 31109152 31109152)) (.spT (.lf 26131209 26131209) (.lf 31070638 31070638)))) (.spT (.spC (.spT (.spC (.spT (.lf 14989892 14989892) (.lf 16086854 16360866)) (.spT (.lf 14971578 14971578) (.lf 16063336 16337348))) (.lf 21154485 21154485)) (.spT (.spC (.spT (.lf 14953334 14953334) (.lf 16047695 16319393)) (.spT (.lf 14935157 14935157) (.lf 16032031 16303729))) (.lf 21117505 21117505))) (.spC (.spT (.lf 26093492 26093492) (.lf 31032500 31032500)) (.spT (.lf 26056119 26056119) (.lf 30994733 30994733)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217608622042866154796818104320, 0, true⟩) (by decide +kernel) c4_B0b_sub_122_p0 c4_B0b_sub_122_p1) c4_B0b_sub_122_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩) (by decide +kernel) c4_B0b_sub_122_p3 c4_B0b_sub_122_p4) c4_B0b_sub_122_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217763364547776827331180494848, 0, true⟩) (by decide +kernel) c4_B0b_sub_122_p6 c4_B0b_sub_122_p7) c4_B0b_sub_122_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217840735800232163598361690112, 0, true⟩) (by decide +kernel) c4_B0b_sub_122_p9 c4_B0b_sub_122_p10) c4_B0b_sub_122_p11)))

private theorem c4_B0b_sub_123_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217918107052687499865542885376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14917049 14917049) (.lf 16008556 16284323)) (.spT (.lf 14899009 14899009) (.lf 15992945 16268713))) (.lf 21080834 21080834)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_123_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217918107052687499865542885376, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14881037 14881037) (.lf 15977358 16248391)) (.spT (.lf 14863131 14863131) (.lf 15953965 16232796))) (.lf 21044470 21044470)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_123_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26019084 26019084) (.lf 30957335 30957335)) (.spT (.lf 25982385 25982385) (.lf 30920300 30920300))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_123_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423217995478305142836132724080640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14845293 14845293) (.lf 15938354 16210982)) (.spT (.lf 14827520 14827520) (.lf 15922790 16195417))) (.lf 21008409 21008409)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_123_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217995478305142836132724080640, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14809814 14809814) (.lf 15907285 16176414)) (.spT (.lf 14792174 14792174) (.lf 15891751 16160880))) (.lf 20972648 20972648)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_123_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25946017 25946017) (.lf 30883626 30883626)) (.spT (.lf 25909978 25909978) (.lf 30847307 30847307))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_123_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218072849557598172399905275904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14774599 14774599) (.lf 15868434 16136792)) (.spT (.lf 14757089 14757089) (.lf 15852930 16121288))) (.lf 20937184 20937184)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_123_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218072849557598172399905275904, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14739644 14739644) (.lf 15837471 16105924)) (.spT (.lf 14722263 14722263) (.lf 15821997 16090450))) (.lf 20902014 20902014)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_123_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25874263 25874263) (.lf 30811341 30811341)) (.spT (.lf 25838869 25838869) (.lf 30775724 30775724))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_123_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218150220810053508667086471168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14704946 14704946) (.lf 15798877 16068897)) (.spT (.lf 14687693 14687693) (.lf 15783433 16053453))) (.lf 20867134 20867134)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_123_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218150220810053508667086471168, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14670503 14670503) (.lf 15768020 16030412)) (.spT (.lf 14653376 14653376) (.lf 15752606 16014998))) (.lf 20832542 20832542)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_123_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25803793 25803793) (.lf 30740451 30740451)) (.spT (.lf 25769031 25769031) (.lf 30705521 30705521))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_123 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14917049 14917049) (.lf 16008556 16284323)) (.spT (.lf 14899009 14899009) (.lf 15992945 16268713))) (.lf 21080834 21080834)) (.spT (.spC (.spT (.lf 14881037 14881037) (.lf 15977358 16248391)) (.spT (.lf 14863131 14863131) (.lf 15953965 16232796))) (.lf 21044470 21044470))) (.spC (.spT (.lf 26019084 26019084) (.lf 30957335 30957335)) (.spT (.lf 25982385 25982385) (.lf 30920300 30920300)))) (.spT (.spC (.spT (.spC (.spT (.lf 14845293 14845293) (.lf 15938354 16210982)) (.spT (.lf 14827520 14827520) (.lf 15922790 16195417))) (.lf 21008409 21008409)) (.spT (.spC (.spT (.lf 14809814 14809814) (.lf 15907285 16176414)) (.spT (.lf 14792174 14792174) (.lf 15891751 16160880))) (.lf 20972648 20972648))) (.spC (.spT (.lf 25946017 25946017) (.lf 30883626 30883626)) (.spT (.lf 25909978 25909978) (.lf 30847307 30847307))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14774599 14774599) (.lf 15868434 16136792)) (.spT (.lf 14757089 14757089) (.lf 15852930 16121288))) (.lf 20937184 20937184)) (.spT (.spC (.spT (.lf 14739644 14739644) (.lf 15837471 16105924)) (.spT (.lf 14722263 14722263) (.lf 15821997 16090450))) (.lf 20902014 20902014))) (.spC (.spT (.lf 25874263 25874263) (.lf 30811341 30811341)) (.spT (.lf 25838869 25838869) (.lf 30775724 30775724)))) (.spT (.spC (.spT (.spC (.spT (.lf 14704946 14704946) (.lf 15798877 16068897)) (.spT (.lf 14687693 14687693) (.lf 15783433 16053453))) (.lf 20867134 20867134)) (.spT (.spC (.spT (.lf 14670503 14670503) (.lf 15768020 16030412)) (.spT (.lf 14653376 14653376) (.lf 15752606 16014998))) (.lf 20832542 20832542))) (.spC (.spT (.lf 25803793 25803793) (.lf 30740451 30740451)) (.spT (.lf 25769031 25769031) (.lf 30705521 30705521)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217918107052687499865542885376, 0, true⟩) (by decide +kernel) c4_B0b_sub_123_p0 c4_B0b_sub_123_p1) c4_B0b_sub_123_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217995478305142836132724080640, 0, true⟩) (by decide +kernel) c4_B0b_sub_123_p3 c4_B0b_sub_123_p4) c4_B0b_sub_123_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218072849557598172399905275904, 0, true⟩) (by decide +kernel) c4_B0b_sub_123_p6 c4_B0b_sub_123_p7) c4_B0b_sub_123_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218150220810053508667086471168, 0, true⟩) (by decide +kernel) c4_B0b_sub_123_p9 c4_B0b_sub_123_p10) c4_B0b_sub_123_p11)))

private theorem c4_B0b_sub_124_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218227592062508844934267666432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14636311 14636311) (.lf 15737462 15997776)) (.spT (.lf 14619309 14619309) (.lf 15714375 15982385))) (.lf 20798235 20798235)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_124_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218227592062508844934267666432, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14602369 14602369) (.lf 15704809 15965904)) (.spT (.lf 14585491 14585491) (.lf 15681860 15950604))) (.lf 20764209 20764209)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_124_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25734581 25734581) (.lf 30670927 30670927)) (.spT (.lf 25700439 25700439) (.lf 30636669 30636669))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_124_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218304963314964181201448861696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14568674 14568674) (.lf 15667099 15927938)) (.spT (.lf 14551918 14551918) (.lf 15651769 15920273))) (.lf 20730462 20730462)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_124_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218304963314964181201448861696, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14535223 14535223) (.lf 15634712 15903136)) (.spT (.lf 14518588 14518588) (.lf 15619473 15872659))) (.lf 20696991 20696991)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_124_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25666601 25666601) (.lf 30602741 30602741)) (.spT (.lf 25633066 25633066) (.lf 30569140 30569140))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_124_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218382334567419517468630056960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14502013 14502013) (.lf 15604238 15858628)) (.spT (.lf 14485498 14485498) (.lf 15589030 15843419))) (.lf 20663793 20663793)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_124_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218382334567419517468630056960, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14469043 14469043) (.lf 15573850 15827496)) (.spT (.lf 14452647 14452647) (.lf 15558671 15812317))) (.lf 20630864 20630864)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_124_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25599828 25599828) (.lf 30535864 30535864)) (.spT (.lf 25566886 25566886) (.lf 30502908 30502908))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_124_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218459705819874853735811252224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14436309 14436309) (.lf 15540602 15798666)) (.spT (.lf 14420030 14420030) (.lf 15525411 15783475))) (.lf 20598204 20598204)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_124_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218459705819874853735811252224, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14403809 14403809) (.lf 15505566 15760867)) (.spT (.lf 14387647 14387647) (.lf 15490439 15745740))) (.lf 20565807 20565807)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_124_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25534237 25534237) (.lf 30470270 30470270)) (.spT (.lf 25501877 25501877) (.lf 30437946 30437946))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_124 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14636311 14636311) (.lf 15737462 15997776)) (.spT (.lf 14619309 14619309) (.lf 15714375 15982385))) (.lf 20798235 20798235)) (.spT (.spC (.spT (.lf 14602369 14602369) (.lf 15704809 15965904)) (.spT (.lf 14585491 14585491) (.lf 15681860 15950604))) (.lf 20764209 20764209))) (.spC (.spT (.lf 25734581 25734581) (.lf 30670927 30670927)) (.spT (.lf 25700439 25700439) (.lf 30636669 30636669)))) (.spT (.spC (.spT (.spC (.spT (.lf 14568674 14568674) (.lf 15667099 15927938)) (.spT (.lf 14551918 14551918) (.lf 15651769 15920273))) (.lf 20730462 20730462)) (.spT (.spC (.spT (.lf 14535223 14535223) (.lf 15634712 15903136)) (.spT (.lf 14518588 14518588) (.lf 15619473 15872659))) (.lf 20696991 20696991))) (.spC (.spT (.lf 25666601 25666601) (.lf 30602741 30602741)) (.spT (.lf 25633066 25633066) (.lf 30569140 30569140))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14502013 14502013) (.lf 15604238 15858628)) (.spT (.lf 14485498 14485498) (.lf 15589030 15843419))) (.lf 20663793 20663793)) (.spT (.spC (.spT (.lf 14469043 14469043) (.lf 15573850 15827496)) (.spT (.lf 14452647 14452647) (.lf 15558671 15812317))) (.lf 20630864 20630864))) (.spC (.spT (.lf 25599828 25599828) (.lf 30535864 30535864)) (.spT (.lf 25566886 25566886) (.lf 30502908 30502908)))) (.spT (.spC (.spT (.spC (.spT (.lf 14436309 14436309) (.lf 15540602 15798666)) (.spT (.lf 14420030 14420030) (.lf 15525411 15783475))) (.lf 20598204 20598204)) (.spT (.spC (.spT (.lf 14403809 14403809) (.lf 15505566 15760867)) (.spT (.lf 14387647 14387647) (.lf 15490439 15745740))) (.lf 20565807 20565807))) (.spC (.spT (.lf 25534237 25534237) (.lf 30470270 30470270)) (.spT (.lf 25501877 25501877) (.lf 30437946 30437946)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218227592062508844934267666432, 0, true⟩) (by decide +kernel) c4_B0b_sub_124_p0 c4_B0b_sub_124_p1) c4_B0b_sub_124_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218304963314964181201448861696, 0, true⟩) (by decide +kernel) c4_B0b_sub_124_p3 c4_B0b_sub_124_p4) c4_B0b_sub_124_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218382334567419517468630056960, 0, true⟩) (by decide +kernel) c4_B0b_sub_124_p6 c4_B0b_sub_124_p7) c4_B0b_sub_124_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218459705819874853735811252224, 0, true⟩) (by decide +kernel) c4_B0b_sub_124_p9 c4_B0b_sub_124_p10) c4_B0b_sub_124_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15215183 15215183) (.lf 16306545 16590091)) (.spT (.lf 15196010 15196010) (.lf 16290636 16574182))) (.lf 21383073 21383073)) (.spT (.spC (.spT (.lf 15176912 15176912) (.lf 16266632 16546734)) (.spT (.lf 15157886 15157886) (.lf 16250755 16530856))) (.lf 21344160 21344160))) (.spC (.spT (.lf 26325062 26325062) (.lf 31267051 31267051)) (.spT (.lf 26285575 26285575) (.lf 28482593 29024185)))) (.spT (.spC (.spT (.spC (.spT (.lf 15138934 15138934) (.lf 16227078 16508749)) (.spT (.lf 15120054 15120054) (.lf 16211231 16484979))) (.lf 21305577 21305577)) (.spT (.spC (.spT (.lf 15101246 15101246) (.lf 16195229 16476987)) (.spT (.lf 15082510 15082510) (.lf 16179413 16453264))) (.lf 21267322 21267322))) (.spC (.spT (.lf 26246451 26246451) (.lf 31187324 31187324)) (.spT (.lf 26207684 26207684) (.lf 31148046 31148046))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15063846 15063846) (.lf 16158990 16434502)) (.spT (.lf 15045252 15045252) (.lf 16135366 16418753))) (.lf 21229391 21229391)) (.spT (.spC (.spT (.lf 15026729 15026729) (.lf 16119416 16395014)) (.spT (.lf 15008276 15008276) (.lf 16103697 16379296))) (.lf 21191780 21191780))) (.spC (.spT (.lf 26169271 26169271) (.lf 31109152 31109152)) (.spT (.lf 26131209 26131209) (.lf 31070638 31070638)))) (.spT (.spC (.spT (.spC (.spT (.lf 14989892 14989892) (.lf 16086854 16360866)) (.spT (.lf 14971578 14971578) (.lf 16063336 16337348))) (.lf 21154485 21154485)) (.spT (.spC (.spT (.lf 14953334 14953334) (.lf 16047695 16319393)) (.spT (.lf 14935157 14935157) (.lf 16032031 16303729))) (.lf 21117505 21117505))) (.spC (.spT (.lf 26093492 26093492) (.lf 31032500 31032500)) (.spT (.lf 26056119 26056119) (.lf 30994733 30994733)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14917049 14917049) (.lf 16008556 16284323)) (.spT (.lf 14899009 14899009) (.lf 15992945 16268713))) (.lf 21080834 21080834)) (.spT (.spC (.spT (.lf 14881037 14881037) (.lf 15977358 16248391)) (.spT (.lf 14863131 14863131) (.lf 15953965 16232796))) (.lf 21044470 21044470))) (.spC (.spT (.lf 26019084 26019084) (.lf 30957335 30957335)) (.spT (.lf 25982385 25982385) (.lf 30920300 30920300)))) (.spT (.spC (.spT (.spC (.spT (.lf 14845293 14845293) (.lf 15938354 16210982)) (.spT (.lf 14827520 14827520) (.lf 15922790 16195417))) (.lf 21008409 21008409)) (.spT (.spC (.spT (.lf 14809814 14809814) (.lf 15907285 16176414)) (.spT (.lf 14792174 14792174) (.lf 15891751 16160880))) (.lf 20972648 20972648))) (.spC (.spT (.lf 25946017 25946017) (.lf 30883626 30883626)) (.spT (.lf 25909978 25909978) (.lf 30847307 30847307))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14774599 14774599) (.lf 15868434 16136792)) (.spT (.lf 14757089 14757089) (.lf 15852930 16121288))) (.lf 20937184 20937184)) (.spT (.spC (.spT (.lf 14739644 14739644) (.lf 15837471 16105924)) (.spT (.lf 14722263 14722263) (.lf 15821997 16090450))) (.lf 20902014 20902014))) (.spC (.spT (.lf 25874263 25874263) (.lf 30811341 30811341)) (.spT (.lf 25838869 25838869) (.lf 30775724 30775724)))) (.spT (.spC (.spT (.spC (.spT (.lf 14704946 14704946) (.lf 15798877 16068897)) (.spT (.lf 14687693 14687693) (.lf 15783433 16053453))) (.lf 20867134 20867134)) (.spT (.spC (.spT (.lf 14670503 14670503) (.lf 15768020 16030412)) (.spT (.lf 14653376 14653376) (.lf 15752606 16014998))) (.lf 20832542 20832542))) (.spC (.spT (.lf 25803793 25803793) (.lf 30740451 30740451)) (.spT (.lf 25769031 25769031) (.lf 30705521 30705521)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14636311 14636311) (.lf 15737462 15997776)) (.spT (.lf 14619309 14619309) (.lf 15714375 15982385))) (.lf 20798235 20798235)) (.spT (.spC (.spT (.lf 14602369 14602369) (.lf 15704809 15965904)) (.spT (.lf 14585491 14585491) (.lf 15681860 15950604))) (.lf 20764209 20764209))) (.spC (.spT (.lf 25734581 25734581) (.lf 30670927 30670927)) (.spT (.lf 25700439 25700439) (.lf 30636669 30636669)))) (.spT (.spC (.spT (.spC (.spT (.lf 14568674 14568674) (.lf 15667099 15927938)) (.spT (.lf 14551918 14551918) (.lf 15651769 15920273))) (.lf 20730462 20730462)) (.spT (.spC (.spT (.lf 14535223 14535223) (.lf 15634712 15903136)) (.spT (.lf 14518588 14518588) (.lf 15619473 15872659))) (.lf 20696991 20696991))) (.spC (.spT (.lf 25666601 25666601) (.lf 30602741 30602741)) (.spT (.lf 25633066 25633066) (.lf 30569140 30569140))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14502013 14502013) (.lf 15604238 15858628)) (.spT (.lf 14485498 14485498) (.lf 15589030 15843419))) (.lf 20663793 20663793)) (.spT (.spC (.spT (.lf 14469043 14469043) (.lf 15573850 15827496)) (.spT (.lf 14452647 14452647) (.lf 15558671 15812317))) (.lf 20630864 20630864))) (.spC (.spT (.lf 25599828 25599828) (.lf 30535864 30535864)) (.spT (.lf 25566886 25566886) (.lf 30502908 30502908)))) (.spT (.spC (.spT (.spC (.spT (.lf 14436309 14436309) (.lf 15540602 15798666)) (.spT (.lf 14420030 14420030) (.lf 15525411 15783475))) (.lf 20598204 20598204)) (.spT (.spC (.spT (.lf 14403809 14403809) (.lf 15505566 15760867)) (.spT (.lf 14387647 14387647) (.lf 15490439 15745740))) (.lf 20565807 20565807))) (.spC (.spT (.lf 25534237 25534237) (.lf 30470270 30470270)) (.spT (.lf 25501877 25501877) (.lf 30437946 30437946)))))) = true) :=
  ⟨c4_B0b_sub_122, c4_B0b_sub_123, c4_B0b_sub_124⟩
