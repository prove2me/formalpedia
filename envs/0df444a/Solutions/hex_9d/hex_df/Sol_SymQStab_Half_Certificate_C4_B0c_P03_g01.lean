-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P03_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:10:52.641548+00:00
-- url     : https://prove2.me/submissions/4a9e99fd-b12d-4b6a-8673-7313fdf3fd8e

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_54_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 318547367 354969283) (.lf 351500542 394787704)) (.spT (.lf 321986053 357988913) (.lf 355294955 398237170))) (.spC (.lf 480778847 559097248) (.lf 480778847 559097248))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_54_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 325467367 361389973) (.lf 359136405 402073393)) (.spT (.lf 329303917 364791053) (.lf 363369840 405954042))) (.spC (.lf 493378107 570470031) (.lf 493378107 570470031))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_54_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 332164516 368300848) (.lf 367317997 409911090)) (.spT (.lf 335421031 371494062) (.lf 370919153 413512247))) (.spC (.lf 505335666 582793293) (.lf 505335666 582793293))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_54_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 339103918 374775608) (.lf 374183634 417163597)) (.spT (.lf 342438273 377670173) (.lf 377862922 420474957))) (.spC (.lf 514555301 592420370) (.lf 514555301 592420370))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_54 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 318547367 354969283) (.lf 351500542 394787704)) (.spT (.lf 321986053 357988913) (.lf 355294955 398237170))) (.spC (.lf 480778847 559097248) (.lf 480778847 559097248))) (.spT (.spC (.spT (.lf 325467367 361389973) (.lf 359136405 402073393)) (.spT (.lf 329303917 364791053) (.lf 363369840 405954042))) (.spC (.lf 493378107 570470031) (.lf 493378107 570470031)))) (.spC (.spT (.spC (.spT (.lf 332164516 368300848) (.lf 367317997 409911090)) (.spT (.lf 335421031 371494062) (.lf 370919153 413512247))) (.spC (.lf 505335666 582793293) (.lf 505335666 582793293))) (.spT (.spC (.spT (.lf 339103918 374775608) (.lf 374183634 417163597)) (.spT (.lf 342438273 377670173) (.lf 377862922 420474957))) (.spC (.lf 514555301 592420370) (.lf 514555301 592420370))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B0c_sub_54_p0 c4_B0c_sub_54_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) c4_B0c_sub_54_p2 c4_B0c_sub_54_p3))

private theorem c4_B0c_sub_55_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 608996544 730511745) (.lf 608996544 730511745)) (.lf 669112083 816764475)) (.spT (.lf 624055806 745255603) (.lf 685657881 833641189))) (.spC (.lf 905642276 1183135723) (.lf 918195733 1193895829))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_55_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 636158561 758801338) (.lf 701968067 849289409)) (.spT (.lf 649960818 772068162) (.lf 717198144 864519485))) (.spC (.lf 949177665 1230436906) (.lf 960432737 1241691977))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_55 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 608996544 730511745) (.lf 608996544 730511745)) (.lf 669112083 816764475)) (.spT (.lf 624055806 745255603) (.lf 685657881 833641189))) (.spC (.lf 905642276 1183135723) (.lf 918195733 1193895829))) (.spT (.spC (.spT (.lf 636158561 758801338) (.lf 701968067 849289409)) (.spT (.lf 649960818 772068162) (.lf 717198144 864519485))) (.spC (.lf 949177665 1230436906) (.lf 960432737 1241691977)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B0c_sub_55_p0 c4_B0c_sub_55_p1)

private theorem c4_B0c_sub_56_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.spC (.lf 1146952448 1596362433) (.lf 1146952448 1596362433)) (.spC (.lf 1362618720 2037497990) (.lf 1362618720 2037497990))) (.spT (.spC (.lf 1199502062 1651597135) (.lf 1199502062 1651597135)) (.lf 1425049458 2097565850))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_56_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.lf 1574176113 2525221190) (.lf 1677373923 2788948926)) (.spT (.lf 1643301611 2595775495) (.lf 1751031061 2865954116))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_56 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1146952448 1596362433) (.lf 1146952448 1596362433)) (.spC (.lf 1362618720 2037497990) (.lf 1362618720 2037497990))) (.spT (.spC (.lf 1199502062 1651597135) (.lf 1199502062 1651597135)) (.lf 1425049458 2097565850))) (.spC (.spT (.lf 1574176113 2525221190) (.lf 1677373923 2788948926)) (.spT (.lf 1643301611 2595775495) (.lf 1751031061 2865954116)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0c_sub_56_p0 c4_B0c_sub_56_p1)

theorem c4_B0c_bot_s0_4 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0c_sub_58_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spC (.spT (.lf 16484082 16484082) (.lf 21379258 21379258)) (.spT (.lf 16439802 16439802) (.lf 21338117 21338117))) (.spT (.lf 16129842 16588941) (.lf 21277027 21277027))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_58_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 26274433 26274433) (.lf 28281423 29160744)) (.spT (.lf 26236431 26236431) (.lf 28240035 29119357))) (.spT (.lf 26180040 26180040) (.lf 28198809 29064375))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_58_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 16087315 16511740) (.lf 16087315 16511740)) (.lf 21196716 21196716)) (.spT (.spC (.lf 15952676 16413453) (.lf 15952676 16413453)) (.lf 21117683 21117683))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_58_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26105973 26105973) (.lf 28133500 28997906)) (.spT (.lf 26033162 26033162) (.lf 28064714 28915363))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_58_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 15881912 16331452) (.lf 15881912 16331452)) (.lf 21039898 21039898)) (.spT (.spC (.lf 15812390 16262244) (.lf 15812390 16262244)) (.lf 20963333 20963333))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_58_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25961578 25961578) (.lf 27996707 28851077)) (.spT (.lf 25891194 25891194) (.lf 27914685 28769056))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_58_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 15758408 16163821) (.lf 15712241 16148432)) (.lf 20887963 20887963)) (.spT (.spC (.lf 15681612 16087545) (.lf 15635670 16072231)) (.lf 20813760 20813760))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_58_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25821982 25821982) (.lf 27860324 28713639)) (.spT (.lf 25753917 25753917) (.lf 27805962 28659277))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_58_p8 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 15583982 16026503) (.spT (.lf 14537861 14537861) (.lf 15553545 15980847))) (.lf 20740700 20740700)) (.spT (.spC (.lf 15488303 15922337) (.spT (.lf 14458579 14458579) (.lf 15480740 15907211))) (.lf 20668757 20668757))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_58_p9 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25686974 25686974) (.lf 27724553 28576949)) (.spT (.lf 25621128 25621128) (.lf 27670509 28509394))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_58_p10 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423210355067125178379748581048320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14419357 14419357) (.lf 15442956 15864715)) (.spT (.lf 14380410 14380410) (.lf 15412823 15834582))) (.lf 20597908 20597908)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_58_p11 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210355067125178379748581048320, 0, true⟩ ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14341735 14341735) (.lf 15365348 15794874)) (.spT (.lf 14303330 14303330) (.lf 15335367 15757398))) (.lf 20528129 20528129)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_58_p12 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25556355 25556355) (.lf 27611065 28453643)) (.spT (.lf 25492634 25492634) (.lf 27557163 28386266))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_58_p13 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423210393752751406047882171645952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14265191 14265191) (.lf 15292911 15712636)) (.spT (.lf 14227316 14227316) (.lf 15255556 15682753))) (.lf 20459398 20459398)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_58_p14 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210393752751406047882171645952, 0, true⟩ ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14189703 14189703) (.lf 15220954 15637071)) (.spT (.lf 14152348 14152348) (.lf 15191255 15599946))) (.lf 20391692 20391692)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_58_p15 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25429940 25429940) (.lf 27503338 28331403)) (.spT (.lf 25368252 25368252) (.lf 27436354 28264420))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_58_p16 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423210432438377633716015762243584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14115248 14115248) (.lf 15147882 15565127)) (.spT (.lf 14078401 14078401) (.lf 15118354 15528217))) (.lf 20324991 20324991)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_58_p17 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210432438377633716015762243584, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14041805 14041805) (.lf 15074177 15490507)) (.spT (.lf 14005457 14005457) (.lf 15044764 15453741))) (.lf 20259273 20259273)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_58_p18 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25307550 25307550) (.lf 27390491 28204165)) (.spT (.lf 25247812 25247812) (.lf 27337046 28164081))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_58 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16484082 16484082) (.lf 21379258 21379258)) (.spT (.lf 16439802 16439802) (.lf 21338117 21338117))) (.spT (.lf 16129842 16588941) (.lf 21277027 21277027))) (.spC (.spC (.spT (.lf 26274433 26274433) (.lf 28281423 29160744)) (.spT (.lf 26236431 26236431) (.lf 28240035 29119357))) (.spT (.lf 26180040 26180040) (.lf 28198809 29064375)))) (.spT (.spC (.spT (.spC (.lf 16087315 16511740) (.lf 16087315 16511740)) (.lf 21196716 21196716)) (.spT (.spC (.lf 15952676 16413453) (.lf 15952676 16413453)) (.lf 21117683 21117683))) (.spC (.spT (.lf 26105973 26105973) (.lf 28133500 28997906)) (.spT (.lf 26033162 26033162) (.lf 28064714 28915363))))) (.spC (.spT (.spC (.spT (.spC (.lf 15881912 16331452) (.lf 15881912 16331452)) (.lf 21039898 21039898)) (.spT (.spC (.lf 15812390 16262244) (.lf 15812390 16262244)) (.lf 20963333 20963333))) (.spC (.spT (.lf 25961578 25961578) (.lf 27996707 28851077)) (.spT (.lf 25891194 25891194) (.lf 27914685 28769056)))) (.spT (.spC (.spT (.spC (.lf 15758408 16163821) (.lf 15712241 16148432)) (.lf 20887963 20887963)) (.spT (.spC (.lf 15681612 16087545) (.lf 15635670 16072231)) (.lf 20813760 20813760))) (.spC (.spT (.lf 25821982 25821982) (.lf 27860324 28713639)) (.spT (.lf 25753917 25753917) (.lf 27805962 28659277)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 15583982 16026503) (.spT (.lf 14537861 14537861) (.lf 15553545 15980847))) (.lf 20740700 20740700)) (.spT (.spC (.lf 15488303 15922337) (.spT (.lf 14458579 14458579) (.lf 15480740 15907211))) (.lf 20668757 20668757))) (.spC (.spT (.lf 25686974 25686974) (.lf 27724553 28576949)) (.spT (.lf 25621128 25621128) (.lf 27670509 28509394)))) (.spT (.spC (.spT (.spC (.spT (.lf 14419357 14419357) (.lf 15442956 15864715)) (.spT (.lf 14380410 14380410) (.lf 15412823 15834582))) (.lf 20597908 20597908)) (.spT (.spC (.spT (.lf 14341735 14341735) (.lf 15365348 15794874)) (.spT (.lf 14303330 14303330) (.lf 15335367 15757398))) (.lf 20528129 20528129))) (.spC (.spT (.lf 25556355 25556355) (.lf 27611065 28453643)) (.spT (.lf 25492634 25492634) (.lf 27557163 28386266))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14265191 14265191) (.lf 15292911 15712636)) (.spT (.lf 14227316 14227316) (.lf 15255556 15682753))) (.lf 20459398 20459398)) (.spT (.spC (.spT (.lf 14189703 14189703) (.lf 15220954 15637071)) (.spT (.lf 14152348 14152348) (.lf 15191255 15599946))) (.lf 20391692 20391692))) (.spC (.spT (.lf 25429940 25429940) (.lf 27503338 28331403)) (.spT (.lf 25368252 25368252) (.lf 27436354 28264420)))) (.spT (.spC (.spT (.spC (.spT (.lf 14115248 14115248) (.lf 15147882 15565127)) (.spT (.lf 14078401 14078401) (.lf 15118354 15528217))) (.lf 20324991 20324991)) (.spT (.spC (.spT (.lf 14041805 14041805) (.lf 15074177 15490507)) (.spT (.lf 14005457 14005457) (.lf 15044764 15453741))) (.lf 20259273 20259273))) (.spC (.spT (.lf 25307550 25307550) (.lf 27390491 28204165)) (.spT (.lf 25247812 25247812) (.lf 27337046 28164081))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0c_sub_58_p0 c4_B0c_sub_58_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0c_sub_58_p2 c4_B0c_sub_58_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0c_sub_58_p4 c4_B0c_sub_58_p5) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0c_sub_58_p6 c4_B0c_sub_58_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0c_sub_58_p8 c4_B0c_sub_58_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210355067125178379748581048320, 0, true⟩) (by decide +kernel) c4_B0c_sub_58_p10 c4_B0c_sub_58_p11) c4_B0c_sub_58_p12)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210393752751406047882171645952, 0, true⟩) (by decide +kernel) c4_B0c_sub_58_p13 c4_B0c_sub_58_p14) c4_B0c_sub_58_p15) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210432438377633716015762243584, 0, true⟩) (by decide +kernel) c4_B0c_sub_58_p16 c4_B0c_sub_58_p17) c4_B0c_sub_58_p18))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 318547367 354969283) (.lf 351500542 394787704)) (.spT (.lf 321986053 357988913) (.lf 355294955 398237170))) (.spC (.lf 480778847 559097248) (.lf 480778847 559097248))) (.spT (.spC (.spT (.lf 325467367 361389973) (.lf 359136405 402073393)) (.spT (.lf 329303917 364791053) (.lf 363369840 405954042))) (.spC (.lf 493378107 570470031) (.lf 493378107 570470031)))) (.spC (.spT (.spC (.spT (.lf 332164516 368300848) (.lf 367317997 409911090)) (.spT (.lf 335421031 371494062) (.lf 370919153 413512247))) (.spC (.lf 505335666 582793293) (.lf 505335666 582793293))) (.spT (.spC (.spT (.lf 339103918 374775608) (.lf 374183634 417163597)) (.spT (.lf 342438273 377670173) (.lf 377862922 420474957))) (.spC (.lf 514555301 592420370) (.lf 514555301 592420370))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 608996544 730511745) (.lf 608996544 730511745)) (.lf 669112083 816764475)) (.spT (.lf 624055806 745255603) (.lf 685657881 833641189))) (.spC (.lf 905642276 1183135723) (.lf 918195733 1193895829))) (.spT (.spC (.spT (.lf 636158561 758801338) (.lf 701968067 849289409)) (.spT (.lf 649960818 772068162) (.lf 717198144 864519485))) (.spC (.lf 949177665 1230436906) (.lf 960432737 1241691977)))) = true) ∧
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1146952448 1596362433) (.lf 1146952448 1596362433)) (.spC (.lf 1362618720 2037497990) (.lf 1362618720 2037497990))) (.spT (.spC (.lf 1199502062 1651597135) (.lf 1199502062 1651597135)) (.lf 1425049458 2097565850))) (.spC (.spT (.lf 1574176113 2525221190) (.lf 1677373923 2788948926)) (.spT (.lf 1643301611 2595775495) (.lf 1751031061 2865954116)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16484082 16484082) (.lf 21379258 21379258)) (.spT (.lf 16439802 16439802) (.lf 21338117 21338117))) (.spT (.lf 16129842 16588941) (.lf 21277027 21277027))) (.spC (.spC (.spT (.lf 26274433 26274433) (.lf 28281423 29160744)) (.spT (.lf 26236431 26236431) (.lf 28240035 29119357))) (.spT (.lf 26180040 26180040) (.lf 28198809 29064375)))) (.spT (.spC (.spT (.spC (.lf 16087315 16511740) (.lf 16087315 16511740)) (.lf 21196716 21196716)) (.spT (.spC (.lf 15952676 16413453) (.lf 15952676 16413453)) (.lf 21117683 21117683))) (.spC (.spT (.lf 26105973 26105973) (.lf 28133500 28997906)) (.spT (.lf 26033162 26033162) (.lf 28064714 28915363))))) (.spC (.spT (.spC (.spT (.spC (.lf 15881912 16331452) (.lf 15881912 16331452)) (.lf 21039898 21039898)) (.spT (.spC (.lf 15812390 16262244) (.lf 15812390 16262244)) (.lf 20963333 20963333))) (.spC (.spT (.lf 25961578 25961578) (.lf 27996707 28851077)) (.spT (.lf 25891194 25891194) (.lf 27914685 28769056)))) (.spT (.spC (.spT (.spC (.lf 15758408 16163821) (.lf 15712241 16148432)) (.lf 20887963 20887963)) (.spT (.spC (.lf 15681612 16087545) (.lf 15635670 16072231)) (.lf 20813760 20813760))) (.spC (.spT (.lf 25821982 25821982) (.lf 27860324 28713639)) (.spT (.lf 25753917 25753917) (.lf 27805962 28659277)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 15583982 16026503) (.spT (.lf 14537861 14537861) (.lf 15553545 15980847))) (.lf 20740700 20740700)) (.spT (.spC (.lf 15488303 15922337) (.spT (.lf 14458579 14458579) (.lf 15480740 15907211))) (.lf 20668757 20668757))) (.spC (.spT (.lf 25686974 25686974) (.lf 27724553 28576949)) (.spT (.lf 25621128 25621128) (.lf 27670509 28509394)))) (.spT (.spC (.spT (.spC (.spT (.lf 14419357 14419357) (.lf 15442956 15864715)) (.spT (.lf 14380410 14380410) (.lf 15412823 15834582))) (.lf 20597908 20597908)) (.spT (.spC (.spT (.lf 14341735 14341735) (.lf 15365348 15794874)) (.spT (.lf 14303330 14303330) (.lf 15335367 15757398))) (.lf 20528129 20528129))) (.spC (.spT (.lf 25556355 25556355) (.lf 27611065 28453643)) (.spT (.lf 25492634 25492634) (.lf 27557163 28386266))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14265191 14265191) (.lf 15292911 15712636)) (.spT (.lf 14227316 14227316) (.lf 15255556 15682753))) (.lf 20459398 20459398)) (.spT (.spC (.spT (.lf 14189703 14189703) (.lf 15220954 15637071)) (.spT (.lf 14152348 14152348) (.lf 15191255 15599946))) (.lf 20391692 20391692))) (.spC (.spT (.lf 25429940 25429940) (.lf 27503338 28331403)) (.spT (.lf 25368252 25368252) (.lf 27436354 28264420)))) (.spT (.spC (.spT (.spC (.spT (.lf 14115248 14115248) (.lf 15147882 15565127)) (.spT (.lf 14078401 14078401) (.lf 15118354 15528217))) (.lf 20324991 20324991)) (.spT (.spC (.spT (.lf 14041805 14041805) (.lf 15074177 15490507)) (.spT (.lf 14005457 14005457) (.lf 15044764 15453741))) (.lf 20259273 20259273))) (.spC (.spT (.lf 25307550 25307550) (.lf 27390491 28204165)) (.spT (.lf 25247812 25247812) (.lf 27337046 28164081))))))) = true) :=
  ⟨c4_B0c_sub_54, c4_B0c_sub_55, c4_B0c_sub_56, c4_B0c_bot_s0_4, c4_B0c_sub_58⟩
