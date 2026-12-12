-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P02_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:20:43.417546+00:00
-- url     : https://prove2.me/submissions/611189e1-8a65-42be-82d8-0839364e8b5c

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

private theorem c4_B0b_sub_47_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9795504 9795504) (.lf 10911778 11070048)) (.spT (.lf 9779651 9779651) (.lf 10901142 11048777))) (.lf 15764228 15764228)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_47_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9763867 9763867) (.lf 10885241 11037125)) (.spT (.lf 9748152 9748152) (.lf 10869319 11021203))) (.lf 15736748 15736748)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_47_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20545555 20545555) (.lf 22742814 23121852)) (.spT (.lf 20521346 20521346) (.lf 22731720 23099664))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_47_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9732505 9732505) (.lf 10853398 11001495)) (.spT (.lf 9716926 9716926) (.lf 10837507 10985605))) (.lf 15709534 15709534)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_47_p4 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9701415 9701415) (.lf 10826975 10975798)) (.spT (.lf 9685970 9685970) (.lf 10811115 10959938))) (.lf 15570221 15806298)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_47_p5 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20497396 20497396) (.lf 22702136 23074875)) (.spT (.lf 20473701 20473701) (.lf 22679945 23052684))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_47_p6 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9670591 9670591) (.lf 10795268 10943266)) (.spT (.lf 9655279 9655279) (.lf 10779447 10927445))) (.lf 15532208 15772520)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_47_p7 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9640032 9640032) (.lf 10764304 10911788)) (.spT (.lf 9624851 9624851) (.lf 10748559 10896043))) (.lf 15494343 15734530)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_47_p8 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20450260 20450260) (.lf 22657796 23032570)) (.spT (.lf 20427067 20427067) (.lf 22646733 23010443))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_47_p9 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9609734 9609734) (.lf 10738060 10881176)) (.spT (.lf 9594682 9594682) (.lf 10722345 10870699))) (.lf 15464106 15704395)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_47_p10 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9579694 9579694) (.lf 10706606 10855059)) (.spT (.lf 9564769 9564769) (.lf 10690930 10839383))) (.spC (.lf 15469857 15694906) (.spT (.lf 14369662 14369662) (.lf 15462299 15687349)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_47_p11 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20404120 20404120) (.lf 22624606 22991634)) (.spT (.lf 20381416 20381416) (.lf 22602533 22969561))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_47 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9795504 9795504) (.lf 10911778 11070048)) (.spT (.lf 9779651 9779651) (.lf 10901142 11048777))) (.lf 15764228 15764228)) (.spT (.spC (.spT (.lf 9763867 9763867) (.lf 10885241 11037125)) (.spT (.lf 9748152 9748152) (.lf 10869319 11021203))) (.lf 15736748 15736748))) (.spC (.spT (.lf 20545555 20545555) (.lf 22742814 23121852)) (.spT (.lf 20521346 20521346) (.lf 22731720 23099664)))) (.spT (.spC (.spT (.spC (.spT (.lf 9732505 9732505) (.lf 10853398 11001495)) (.spT (.lf 9716926 9716926) (.lf 10837507 10985605))) (.lf 15709534 15709534)) (.spT (.spC (.spT (.lf 9701415 9701415) (.lf 10826975 10975798)) (.spT (.lf 9685970 9685970) (.lf 10811115 10959938))) (.lf 15570221 15806298))) (.spC (.spT (.lf 20497396 20497396) (.lf 22702136 23074875)) (.spT (.lf 20473701 20473701) (.lf 22679945 23052684))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9670591 9670591) (.lf 10795268 10943266)) (.spT (.lf 9655279 9655279) (.lf 10779447 10927445))) (.lf 15532208 15772520)) (.spT (.spC (.spT (.lf 9640032 9640032) (.lf 10764304 10911788)) (.spT (.lf 9624851 9624851) (.lf 10748559 10896043))) (.lf 15494343 15734530))) (.spC (.spT (.lf 20450260 20450260) (.lf 22657796 23032570)) (.spT (.lf 20427067 20427067) (.lf 22646733 23010443)))) (.spT (.spC (.spT (.spC (.spT (.lf 9609734 9609734) (.lf 10738060 10881176)) (.spT (.lf 9594682 9594682) (.lf 10722345 10870699))) (.lf 15464106 15704395)) (.spT (.spC (.spT (.lf 9579694 9579694) (.lf 10706606 10855059)) (.spT (.lf 9564769 9564769) (.lf 10690930 10839383))) (.spC (.lf 15469857 15694906) (.spT (.lf 14369662 14369662) (.lf 15462299 15687349))))) (.spC (.spT (.lf 20404120 20404120) (.lf 22624606 22991634)) (.spT (.lf 20381416 20381416) (.lf 22602533 22969561)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩) (by decide +kernel) c4_B0b_sub_47_p0 c4_B0b_sub_47_p1) c4_B0b_sub_47_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩) (by decide +kernel) c4_B0b_sub_47_p3 c4_B0b_sub_47_p4) c4_B0b_sub_47_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩) (by decide +kernel) c4_B0b_sub_47_p6 c4_B0b_sub_47_p7) c4_B0b_sub_47_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩) (by decide +kernel) c4_B0b_sub_47_p9 c4_B0b_sub_47_p10) c4_B0b_sub_47_p11)))

private theorem c4_B0b_sub_48_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9549907 9549907) (.lf 11953160 11953160)) (.spT (.lf 9535108 9535108) (.lf 11939167 11939167))) (.spC (.spT (.lf 14356413 14356413) (.lf 15440196 15673050)) (.spT (.lf 14343226 14343226) (.lf 15425103 15650410)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_48_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9520372 9520372) (.lf 11925235 11925235)) (.spT (.lf 9505697 9505697) (.lf 11911365 11911365))) (.spC (.spT (.lf 14330099 14330099) (.lf 15417703 15644100)) (.spT (.lf 14317033 14317033) (.lf 15410175 15636572)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_48_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20358951 20358951) (.lf 22580425 22947175)) (.spT (.lf 20336723 20336723) (.lf 22558417 22925167))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_48_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9491084 9491084) (.lf 11897555 11897555)) (.spT (.lf 9476532 9476532) (.lf 11883806 11883806))) (.spC (.spT (.lf 14304027 14304027) (.lf 15395130 15621658)) (.spT (.lf 14291080 14291080) (.lf 15380103 15606631)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_48_p4 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9462041 9462041) (.lf 11870117 11870117)) (.spT (.lf 9447610 9447610) (.lf 11856487 11856487))) (.spC (.spT (.lf 14278193 14278193) (.lf 15372619 15599063)) (.spT (.lf 14265365 14265365) (.lf 15357621 15584065)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_48_p5 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20314728 20314728) (.lf 22547333 22913850)) (.spT (.lf 20292963 20292963) (.lf 22514401 22880918))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_48_p6 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9433240 9433240) (.lf 11842917 11842917)) (.spT (.lf 9418929 9418929) (.lf 11829406 11829406))) (.spC (.spT (.lf 14252595 14252595) (.lf 15342492 15566906)) (.spT (.lf 14239883 14239883) (.lf 15335008 15559422)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_48_p7 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9404677 9404677) (.lf 11815953 11815953)) (.spT (.lf 9390484 9390484) (.lf 11802558 11802558))) (.spC (.spT (.lf 14227229 14227229) (.lf 15323049 15543354)) (.spT (.lf 14214633 14214633) (.lf 15308093 15528398)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_48_p8 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20271425 20271425) (.lf 22503316 22860900)) (.spT (.lf 20250112 20250112) (.lf 22481426 22839010))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_48_p9 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9376350 9376350) (.lf 11789222 11789222)) (.spT (.lf 9362274 9362274) (.lf 11775942 11775942))) (.spC (.spT (.lf 14202093 14202093) (.lf 15293151 15516330)) (.spT (.lf 14189611 14189611) (.lf 15285687 15508867)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_48_p10 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9348256 9348256) (.lf 11762720 11762720)) (.spT (.lf 9334295 9334295) (.lf 11749554 11749554))) (.spC (.spT (.lf 14177184 14177184) (.lf 15273620 15493957)) (.spT (.lf 14164814 14164814) (.lf 15258697 15479034)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_48_p11 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20229020 20229020) (.lf 22459408 22827730)) (.spT (.lf 20208147 20208147) (.lf 22437560 22794959))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_48 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9549907 9549907) (.lf 11953160 11953160)) (.spT (.lf 9535108 9535108) (.lf 11939167 11939167))) (.spC (.spT (.lf 14356413 14356413) (.lf 15440196 15673050)) (.spT (.lf 14343226 14343226) (.lf 15425103 15650410)))) (.spT (.spC (.spT (.lf 9520372 9520372) (.lf 11925235 11925235)) (.spT (.lf 9505697 9505697) (.lf 11911365 11911365))) (.spC (.spT (.lf 14330099 14330099) (.lf 15417703 15644100)) (.spT (.lf 14317033 14317033) (.lf 15410175 15636572))))) (.spC (.spT (.lf 20358951 20358951) (.lf 22580425 22947175)) (.spT (.lf 20336723 20336723) (.lf 22558417 22925167)))) (.spT (.spC (.spT (.spC (.spT (.lf 9491084 9491084) (.lf 11897555 11897555)) (.spT (.lf 9476532 9476532) (.lf 11883806 11883806))) (.spC (.spT (.lf 14304027 14304027) (.lf 15395130 15621658)) (.spT (.lf 14291080 14291080) (.lf 15380103 15606631)))) (.spT (.spC (.spT (.lf 9462041 9462041) (.lf 11870117 11870117)) (.spT (.lf 9447610 9447610) (.lf 11856487 11856487))) (.spC (.spT (.lf 14278193 14278193) (.lf 15372619 15599063)) (.spT (.lf 14265365 14265365) (.lf 15357621 15584065))))) (.spC (.spT (.lf 20314728 20314728) (.lf 22547333 22913850)) (.spT (.lf 20292963 20292963) (.lf 22514401 22880918))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9433240 9433240) (.lf 11842917 11842917)) (.spT (.lf 9418929 9418929) (.lf 11829406 11829406))) (.spC (.spT (.lf 14252595 14252595) (.lf 15342492 15566906)) (.spT (.lf 14239883 14239883) (.lf 15335008 15559422)))) (.spT (.spC (.spT (.lf 9404677 9404677) (.lf 11815953 11815953)) (.spT (.lf 9390484 9390484) (.lf 11802558 11802558))) (.spC (.spT (.lf 14227229 14227229) (.lf 15323049 15543354)) (.spT (.lf 14214633 14214633) (.lf 15308093 15528398))))) (.spC (.spT (.lf 20271425 20271425) (.lf 22503316 22860900)) (.spT (.lf 20250112 20250112) (.lf 22481426 22839010)))) (.spT (.spC (.spT (.spC (.spT (.lf 9376350 9376350) (.lf 11789222 11789222)) (.spT (.lf 9362274 9362274) (.lf 11775942 11775942))) (.spC (.spT (.lf 14202093 14202093) (.lf 15293151 15516330)) (.spT (.lf 14189611 14189611) (.lf 15285687 15508867)))) (.spT (.spC (.spT (.lf 9348256 9348256) (.lf 11762720 11762720)) (.spT (.lf 9334295 9334295) (.lf 11749554 11749554))) (.spC (.spT (.lf 14177184 14177184) (.lf 15273620 15493957)) (.spT (.lf 14164814 14164814) (.lf 15258697 15479034))))) (.spC (.spT (.lf 20229020 20229020) (.lf 22459408 22827730)) (.spT (.lf 20208147 20208147) (.lf 22437560 22794959)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩) (by decide +kernel) c4_B0b_sub_48_p0 c4_B0b_sub_48_p1) c4_B0b_sub_48_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩) (by decide +kernel) c4_B0b_sub_48_p3 c4_B0b_sub_48_p4) c4_B0b_sub_48_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩) (by decide +kernel) c4_B0b_sub_48_p6 c4_B0b_sub_48_p7) c4_B0b_sub_48_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩) (by decide +kernel) c4_B0b_sub_48_p9 c4_B0b_sub_48_p10) c4_B0b_sub_48_p11)))

private theorem c4_B0b_sub_49_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9320391 9320391) (.lf 11736445 11736445)) (.spT (.lf 9306545 9306545) (.lf 11723392 11723392))) (.spC (.spT (.lf 14152499 14152499) (.lf 15251326 15473047)) (.spT (.lf 14140240 14140240) (.lf 15236432 15458153)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_49_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9292754 9292754) (.lf 11710395 11710395)) (.spT (.lf 9279020 9279020) (.lf 11697453 11697453))) (.spC (.spT (.lf 14128035 14128035) (.lf 15229051 15447200)) (.spT (.lf 14115886 14115886) (.lf 15214178 15432328)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_49_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20187490 20187490) (.lf 22422490 22779445)) (.spT (.lf 20167046 20167046) (.lf 22400571 22768486))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_49_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9265341 9265341) (.lf 11684566 11684566)) (.spT (.lf 9251718 9251718) (.lf 11671733 11671733))) (.spC (.spT (.lf 14103790 14103790) (.lf 15199332 15419967)) (.spT (.lf 14091749 14091749) (.lf 15191910 15412546)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_49_p4 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9238150 9238150) (.lf 11658955 11658955)) (.spT (.lf 9224636 9224636) (.lf 11646231 11646231))) (.spC (.spT (.lf 14079761 14079761) (.lf 15177110 15397663)) (.spT (.lf 14067826 14067826) (.lf 15169703 15390256)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_49_p5 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20146812 20146812) (.lf 22389692 22751927)) (.spT (.lf 20126787 20126787) (.lf 22367827 22730062))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_49_p6 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9211177 9211177) (.lf 11633561 11633561)) (.spT (.lf 9197773 9197773) (.lf 11620944 11620944))) (.spC (.spT (.lf 14055944 14055944) (.lf 15154842 15373186)) (.spT (.lf 14044115 14044115) (.lf 15147449 15365793)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_49_p7 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9184421 9184421) (.lf 11608380 11608380)) (.spT (.lf 9171124 9171124) (.lf 11595869 11595869))) (.spC (.spT (.lf 14032338 14032338) (.lf 15132653 15352095)) (.spT (.lf 14020614 14020614) (.lf 15125272 15344713)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_49_p8 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20106967 20106967) (.lf 22356841 22710278)) (.spT (.lf 20087349 20087349) (.lf 22335030 22688467))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_49_p9 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9157879 9157879) (.lf 11583410 11583410)) (.spT (.lf 9144687 9144687) (.lf 11571003 11571003))) (.spC (.spT (.lf 14008941 14008941) (.lf 15110490 15327725)) (.spT (.lf 13997319 13997319) (.lf 15103126 15320361)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_49_p10 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9131548 9131548) (.lf 11558648 11558648)) (.spT (.lf 9118460 9118460) (.lf 11546344 11546344))) (.spC (.spT (.lf 13985748 13985748) (.lf 15091030 15308172)) (.spT (.lf 13974229 13974229) (.lf 15076307 15293449)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_49_p11 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20067932 20067932) (.lf 22313218 22669505)) (.spT (.lf 20048713 20048713) (.lf 22302339 22658626))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_49 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9320391 9320391) (.lf 11736445 11736445)) (.spT (.lf 9306545 9306545) (.lf 11723392 11723392))) (.spC (.spT (.lf 14152499 14152499) (.lf 15251326 15473047)) (.spT (.lf 14140240 14140240) (.lf 15236432 15458153)))) (.spT (.spC (.spT (.lf 9292754 9292754) (.lf 11710395 11710395)) (.spT (.lf 9279020 9279020) (.lf 11697453 11697453))) (.spC (.spT (.lf 14128035 14128035) (.lf 15229051 15447200)) (.spT (.lf 14115886 14115886) (.lf 15214178 15432328))))) (.spC (.spT (.lf 20187490 20187490) (.lf 22422490 22779445)) (.spT (.lf 20167046 20167046) (.lf 22400571 22768486)))) (.spT (.spC (.spT (.spC (.spT (.lf 9265341 9265341) (.lf 11684566 11684566)) (.spT (.lf 9251718 9251718) (.lf 11671733 11671733))) (.spC (.spT (.lf 14103790 14103790) (.lf 15199332 15419967)) (.spT (.lf 14091749 14091749) (.lf 15191910 15412546)))) (.spT (.spC (.spT (.lf 9238150 9238150) (.lf 11658955 11658955)) (.spT (.lf 9224636 9224636) (.lf 11646231 11646231))) (.spC (.spT (.lf 14079761 14079761) (.lf 15177110 15397663)) (.spT (.lf 14067826 14067826) (.lf 15169703 15390256))))) (.spC (.spT (.lf 20146812 20146812) (.lf 22389692 22751927)) (.spT (.lf 20126787 20126787) (.lf 22367827 22730062))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9211177 9211177) (.lf 11633561 11633561)) (.spT (.lf 9197773 9197773) (.lf 11620944 11620944))) (.spC (.spT (.lf 14055944 14055944) (.lf 15154842 15373186)) (.spT (.lf 14044115 14044115) (.lf 15147449 15365793)))) (.spT (.spC (.spT (.lf 9184421 9184421) (.lf 11608380 11608380)) (.spT (.lf 9171124 9171124) (.lf 11595869 11595869))) (.spC (.spT (.lf 14032338 14032338) (.lf 15132653 15352095)) (.spT (.lf 14020614 14020614) (.lf 15125272 15344713))))) (.spC (.spT (.lf 20106967 20106967) (.lf 22356841 22710278)) (.spT (.lf 20087349 20087349) (.lf 22335030 22688467)))) (.spT (.spC (.spT (.spC (.spT (.lf 9157879 9157879) (.lf 11583410 11583410)) (.spT (.lf 9144687 9144687) (.lf 11571003 11571003))) (.spC (.spT (.lf 14008941 14008941) (.lf 15110490 15327725)) (.spT (.lf 13997319 13997319) (.lf 15103126 15320361)))) (.spT (.spC (.spT (.lf 9131548 9131548) (.lf 11558648 11558648)) (.spT (.lf 9118460 9118460) (.lf 11546344 11546344))) (.spC (.spT (.lf 13985748 13985748) (.lf 15091030 15308172)) (.spT (.lf 13974229 13974229) (.lf 15076307 15293449))))) (.spC (.spT (.lf 20067932 20067932) (.lf 22313218 22669505)) (.spT (.lf 20048713 20048713) (.lf 22302339 22658626)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩) (by decide +kernel) c4_B0b_sub_49_p0 c4_B0b_sub_49_p1) c4_B0b_sub_49_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩) (by decide +kernel) c4_B0b_sub_49_p3 c4_B0b_sub_49_p4) c4_B0b_sub_49_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩) (by decide +kernel) c4_B0b_sub_49_p6 c4_B0b_sub_49_p7) c4_B0b_sub_49_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩) (by decide +kernel) c4_B0b_sub_49_p9 c4_B0b_sub_49_p10) c4_B0b_sub_49_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9795504 9795504) (.lf 10911778 11070048)) (.spT (.lf 9779651 9779651) (.lf 10901142 11048777))) (.lf 15764228 15764228)) (.spT (.spC (.spT (.lf 9763867 9763867) (.lf 10885241 11037125)) (.spT (.lf 9748152 9748152) (.lf 10869319 11021203))) (.lf 15736748 15736748))) (.spC (.spT (.lf 20545555 20545555) (.lf 22742814 23121852)) (.spT (.lf 20521346 20521346) (.lf 22731720 23099664)))) (.spT (.spC (.spT (.spC (.spT (.lf 9732505 9732505) (.lf 10853398 11001495)) (.spT (.lf 9716926 9716926) (.lf 10837507 10985605))) (.lf 15709534 15709534)) (.spT (.spC (.spT (.lf 9701415 9701415) (.lf 10826975 10975798)) (.spT (.lf 9685970 9685970) (.lf 10811115 10959938))) (.lf 15570221 15806298))) (.spC (.spT (.lf 20497396 20497396) (.lf 22702136 23074875)) (.spT (.lf 20473701 20473701) (.lf 22679945 23052684))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9670591 9670591) (.lf 10795268 10943266)) (.spT (.lf 9655279 9655279) (.lf 10779447 10927445))) (.lf 15532208 15772520)) (.spT (.spC (.spT (.lf 9640032 9640032) (.lf 10764304 10911788)) (.spT (.lf 9624851 9624851) (.lf 10748559 10896043))) (.lf 15494343 15734530))) (.spC (.spT (.lf 20450260 20450260) (.lf 22657796 23032570)) (.spT (.lf 20427067 20427067) (.lf 22646733 23010443)))) (.spT (.spC (.spT (.spC (.spT (.lf 9609734 9609734) (.lf 10738060 10881176)) (.spT (.lf 9594682 9594682) (.lf 10722345 10870699))) (.lf 15464106 15704395)) (.spT (.spC (.spT (.lf 9579694 9579694) (.lf 10706606 10855059)) (.spT (.lf 9564769 9564769) (.lf 10690930 10839383))) (.spC (.lf 15469857 15694906) (.spT (.lf 14369662 14369662) (.lf 15462299 15687349))))) (.spC (.spT (.lf 20404120 20404120) (.lf 22624606 22991634)) (.spT (.lf 20381416 20381416) (.lf 22602533 22969561)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9549907 9549907) (.lf 11953160 11953160)) (.spT (.lf 9535108 9535108) (.lf 11939167 11939167))) (.spC (.spT (.lf 14356413 14356413) (.lf 15440196 15673050)) (.spT (.lf 14343226 14343226) (.lf 15425103 15650410)))) (.spT (.spC (.spT (.lf 9520372 9520372) (.lf 11925235 11925235)) (.spT (.lf 9505697 9505697) (.lf 11911365 11911365))) (.spC (.spT (.lf 14330099 14330099) (.lf 15417703 15644100)) (.spT (.lf 14317033 14317033) (.lf 15410175 15636572))))) (.spC (.spT (.lf 20358951 20358951) (.lf 22580425 22947175)) (.spT (.lf 20336723 20336723) (.lf 22558417 22925167)))) (.spT (.spC (.spT (.spC (.spT (.lf 9491084 9491084) (.lf 11897555 11897555)) (.spT (.lf 9476532 9476532) (.lf 11883806 11883806))) (.spC (.spT (.lf 14304027 14304027) (.lf 15395130 15621658)) (.spT (.lf 14291080 14291080) (.lf 15380103 15606631)))) (.spT (.spC (.spT (.lf 9462041 9462041) (.lf 11870117 11870117)) (.spT (.lf 9447610 9447610) (.lf 11856487 11856487))) (.spC (.spT (.lf 14278193 14278193) (.lf 15372619 15599063)) (.spT (.lf 14265365 14265365) (.lf 15357621 15584065))))) (.spC (.spT (.lf 20314728 20314728) (.lf 22547333 22913850)) (.spT (.lf 20292963 20292963) (.lf 22514401 22880918))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9433240 9433240) (.lf 11842917 11842917)) (.spT (.lf 9418929 9418929) (.lf 11829406 11829406))) (.spC (.spT (.lf 14252595 14252595) (.lf 15342492 15566906)) (.spT (.lf 14239883 14239883) (.lf 15335008 15559422)))) (.spT (.spC (.spT (.lf 9404677 9404677) (.lf 11815953 11815953)) (.spT (.lf 9390484 9390484) (.lf 11802558 11802558))) (.spC (.spT (.lf 14227229 14227229) (.lf 15323049 15543354)) (.spT (.lf 14214633 14214633) (.lf 15308093 15528398))))) (.spC (.spT (.lf 20271425 20271425) (.lf 22503316 22860900)) (.spT (.lf 20250112 20250112) (.lf 22481426 22839010)))) (.spT (.spC (.spT (.spC (.spT (.lf 9376350 9376350) (.lf 11789222 11789222)) (.spT (.lf 9362274 9362274) (.lf 11775942 11775942))) (.spC (.spT (.lf 14202093 14202093) (.lf 15293151 15516330)) (.spT (.lf 14189611 14189611) (.lf 15285687 15508867)))) (.spT (.spC (.spT (.lf 9348256 9348256) (.lf 11762720 11762720)) (.spT (.lf 9334295 9334295) (.lf 11749554 11749554))) (.spC (.spT (.lf 14177184 14177184) (.lf 15273620 15493957)) (.spT (.lf 14164814 14164814) (.lf 15258697 15479034))))) (.spC (.spT (.lf 20229020 20229020) (.lf 22459408 22827730)) (.spT (.lf 20208147 20208147) (.lf 22437560 22794959)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9320391 9320391) (.lf 11736445 11736445)) (.spT (.lf 9306545 9306545) (.lf 11723392 11723392))) (.spC (.spT (.lf 14152499 14152499) (.lf 15251326 15473047)) (.spT (.lf 14140240 14140240) (.lf 15236432 15458153)))) (.spT (.spC (.spT (.lf 9292754 9292754) (.lf 11710395 11710395)) (.spT (.lf 9279020 9279020) (.lf 11697453 11697453))) (.spC (.spT (.lf 14128035 14128035) (.lf 15229051 15447200)) (.spT (.lf 14115886 14115886) (.lf 15214178 15432328))))) (.spC (.spT (.lf 20187490 20187490) (.lf 22422490 22779445)) (.spT (.lf 20167046 20167046) (.lf 22400571 22768486)))) (.spT (.spC (.spT (.spC (.spT (.lf 9265341 9265341) (.lf 11684566 11684566)) (.spT (.lf 9251718 9251718) (.lf 11671733 11671733))) (.spC (.spT (.lf 14103790 14103790) (.lf 15199332 15419967)) (.spT (.lf 14091749 14091749) (.lf 15191910 15412546)))) (.spT (.spC (.spT (.lf 9238150 9238150) (.lf 11658955 11658955)) (.spT (.lf 9224636 9224636) (.lf 11646231 11646231))) (.spC (.spT (.lf 14079761 14079761) (.lf 15177110 15397663)) (.spT (.lf 14067826 14067826) (.lf 15169703 15390256))))) (.spC (.spT (.lf 20146812 20146812) (.lf 22389692 22751927)) (.spT (.lf 20126787 20126787) (.lf 22367827 22730062))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9211177 9211177) (.lf 11633561 11633561)) (.spT (.lf 9197773 9197773) (.lf 11620944 11620944))) (.spC (.spT (.lf 14055944 14055944) (.lf 15154842 15373186)) (.spT (.lf 14044115 14044115) (.lf 15147449 15365793)))) (.spT (.spC (.spT (.lf 9184421 9184421) (.lf 11608380 11608380)) (.spT (.lf 9171124 9171124) (.lf 11595869 11595869))) (.spC (.spT (.lf 14032338 14032338) (.lf 15132653 15352095)) (.spT (.lf 14020614 14020614) (.lf 15125272 15344713))))) (.spC (.spT (.lf 20106967 20106967) (.lf 22356841 22710278)) (.spT (.lf 20087349 20087349) (.lf 22335030 22688467)))) (.spT (.spC (.spT (.spC (.spT (.lf 9157879 9157879) (.lf 11583410 11583410)) (.spT (.lf 9144687 9144687) (.lf 11571003 11571003))) (.spC (.spT (.lf 14008941 14008941) (.lf 15110490 15327725)) (.spT (.lf 13997319 13997319) (.lf 15103126 15320361)))) (.spT (.spC (.spT (.lf 9131548 9131548) (.lf 11558648 11558648)) (.spT (.lf 9118460 9118460) (.lf 11546344 11546344))) (.spC (.spT (.lf 13985748 13985748) (.lf 15091030 15308172)) (.spT (.lf 13974229 13974229) (.lf 15076307 15293449))))) (.spC (.spT (.lf 20067932 20067932) (.lf 22313218 22669505)) (.spT (.lf 20048713 20048713) (.lf 22302339 22658626)))))) = true) :=
  ⟨c4_B0b_sub_47, c4_B0b_sub_48, c4_B0b_sub_49⟩
