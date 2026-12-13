-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P04_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:41:00.220366+00:00
-- url     : https://prove2.me/submissions/d7889da0-d2a9-43bf-82d5-a8273014d8f3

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_81_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11195618 11195618) (.lf 11928969 12964030)) (.spT (.lf 11177902 11177902) (.lf 11911529 12940777))) (.lf 17631595 17631595)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_81_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11160268 11160268) (.lf 11888233 12912216)) (.spT (.lf 11142718 11142718) (.lf 11876635 12900618))) (.lf 17592960 17592960)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_81_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22787471 22787471) (.lf 24209126 26346840)) (.spT (.lf 22746142 22746142) (.lf 24173715 26299625))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_81_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11125249 11125249) (.lf 11859294 12880605)) (.spT (.lf 11107862 11107862) (.lf 11841931 12863242))) (.lf 17554727 17554727)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_81_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11090556 11090556) (.lf 11830313 12845146)) (.spT (.lf 11073330 11073330) (.lf 11812991 12822051))) (.lf 17516890 17516890)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_81_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22705273 22705273) (.lf 24126501 26253058)) (.spT (.lf 22664856 22664856) (.lf 24091228 26206028))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_81_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11056185 11056185) (.lf 11797057 12804823)) (.spT (.lf 11039118 11039118) (.lf 11779776 12787542))) (.lf 17479444 17479444)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_81_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11022131 11022131) (.lf 11762593 12770873)) (.spT (.lf 11005221 11005221) (.lf 11745355 12747888))) (.lf 17442383 17442383)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_81_p8 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22624886 22624886) (.lf 24057948 26164231)) (.spT (.lf 22585356 22585356) (.lf 24022741 26117288))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_81_p9 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10988389 10988389) (.lf 11733915 12732370)) (.spT (.lf 10971635 10971635) (.lf 11710975 12709430))) (.lf 17405702 17405702)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_81_p10 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10954957 10954957) (.lf 11699606 12694151)) (.spT (.lf 10938356 10938356) (.lf 11688169 12676996))) (.lf 17369396 17369396)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_81_p11 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22546261 22546261) (.lf 23975919 26062028)) (.spT (.lf 22507595 22507595) (.lf 23952528 26026942))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_81 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11195618 11195618) (.lf 11928969 12964030)) (.spT (.lf 11177902 11177902) (.lf 11911529 12940777))) (.lf 17631595 17631595)) (.spT (.spC (.spT (.lf 11160268 11160268) (.lf 11888233 12912216)) (.spT (.lf 11142718 11142718) (.lf 11876635 12900618))) (.lf 17592960 17592960))) (.spC (.spT (.lf 22787471 22787471) (.lf 24209126 26346840)) (.spT (.lf 22746142 22746142) (.lf 24173715 26299625)))) (.spT (.spC (.spT (.spC (.spT (.lf 11125249 11125249) (.lf 11859294 12880605)) (.spT (.lf 11107862 11107862) (.lf 11841931 12863242))) (.lf 17554727 17554727)) (.spT (.spC (.spT (.lf 11090556 11090556) (.lf 11830313 12845146)) (.spT (.lf 11073330 11073330) (.lf 11812991 12822051))) (.lf 17516890 17516890))) (.spC (.spT (.lf 22705273 22705273) (.lf 24126501 26253058)) (.spT (.lf 22664856 22664856) (.lf 24091228 26206028))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11056185 11056185) (.lf 11797057 12804823)) (.spT (.lf 11039118 11039118) (.lf 11779776 12787542))) (.lf 17479444 17479444)) (.spT (.spC (.spT (.lf 11022131 11022131) (.lf 11762593 12770873)) (.spT (.lf 11005221 11005221) (.lf 11745355 12747888))) (.lf 17442383 17442383))) (.spC (.spT (.lf 22624886 22624886) (.lf 24057948 26164231)) (.spT (.lf 22585356 22585356) (.lf 24022741 26117288)))) (.spT (.spC (.spT (.spC (.spT (.lf 10988389 10988389) (.lf 11733915 12732370)) (.spT (.lf 10971635 10971635) (.lf 11710975 12709430))) (.lf 17405702 17405702)) (.spT (.spC (.spT (.lf 10954957 10954957) (.lf 11699606 12694151)) (.spT (.lf 10938356 10938356) (.lf 11688169 12676996))) (.lf 17369396 17369396))) (.spC (.spT (.lf 22546261 22546261) (.lf 23975919 26062028)) (.spT (.lf 22507595 22507595) (.lf 23952528 26026942)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩) (by decide +kernel) c4_B1b_sub_81_p0 c4_B1b_sub_81_p1) c4_B1b_sub_81_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩) (by decide +kernel) c4_B1b_sub_81_p3 c4_B1b_sub_81_p4) c4_B1b_sub_81_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩) (by decide +kernel) c4_B1b_sub_81_p6 c4_B1b_sub_81_p7) c4_B1b_sub_81_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩) (by decide +kernel) c4_B1b_sub_81_p9 c4_B1b_sub_81_p10) c4_B1b_sub_81_p11)))

private theorem c4_B1b_sub_82_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10921830 10921830) (.lf 11671154 12661425)) (.spT (.lf 10905379 10905379) (.lf 11654032 12638596))) (.lf 17333460 17333460)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_82_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10889003 10889003) (.lf 11644458 12627021)) (.spT (.lf 10872701 10872701) (.lf 11621781 12604344))) (.lf 17297889 17297889)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_82_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22469352 22469352) (.lf 23908091 25983083)) (.spT (.lf 22431526 22431526) (.lf 23884755 25948079))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_82_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10856472 10856472) (.lf 11604749 12584514)) (.spT (.lf 10840317 10840317) (.lf 11593438 12573203))) (.lf 17262678 17262678)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_82_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10824235 10824235) (.lf 11582083 12555394)) (.spT (.lf 10808224 10808224) (.lf 11559506 12532816))) (.lf 17227823 17227823)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_82_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22394112 22394112) (.lf 23838122 25904697)) (.spT (.lf 22357104 22357104) (.lf 23803237 25858183))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_82_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10792286 10792286) (.lf 11548231 12516881)) (.spT (.lf 10776419 10776419) (.lf 11531348 12499998))) (.lf 17193318 17193318)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_82_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10760622 10760622) (.lf 11514431 12480965)) (.spT (.lf 10744897 10744897) (.lf 11503192 12464106))) (.lf 17159160 17159160)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_82_p8 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22320498 22320498) (.lf 23780002 25824281)) (.spT (.lf 22284288 22284288) (.lf 23745236 25777926))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_82_p9 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10729240 10729240) (.lf 11486391 12446904)) (.spT (.lf 10713654 10713654) (.lf 11469574 12430086))) (.lf 17125344 17125344)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_82_p10 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10698136 10698136) (.lf 11452701 12412510)) (.spT (.lf 10682687 10682687) (.lf 11441517 12395734))) (.lf 17091865 17091865)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_82_p11 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22248468 22248468) (.lf 23698881 25732456)) (.spT (.lf 22213035 22213035) (.lf 23675783 25697808))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_82 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10921830 10921830) (.lf 11671154 12661425)) (.spT (.lf 10905379 10905379) (.lf 11654032 12638596))) (.lf 17333460 17333460)) (.spT (.spC (.spT (.lf 10889003 10889003) (.lf 11644458 12627021)) (.spT (.lf 10872701 10872701) (.lf 11621781 12604344))) (.lf 17297889 17297889))) (.spC (.spT (.lf 22469352 22469352) (.lf 23908091 25983083)) (.spT (.lf 22431526 22431526) (.lf 23884755 25948079)))) (.spT (.spC (.spT (.spC (.spT (.lf 10856472 10856472) (.lf 11604749 12584514)) (.spT (.lf 10840317 10840317) (.lf 11593438 12573203))) (.lf 17262678 17262678)) (.spT (.spC (.spT (.lf 10824235 10824235) (.lf 11582083 12555394)) (.spT (.lf 10808224 10808224) (.lf 11559506 12532816))) (.lf 17227823 17227823))) (.spC (.spT (.lf 22394112 22394112) (.lf 23838122 25904697)) (.spT (.lf 22357104 22357104) (.lf 23803237 25858183))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10792286 10792286) (.lf 11548231 12516881)) (.spT (.lf 10776419 10776419) (.lf 11531348 12499998))) (.lf 17193318 17193318)) (.spT (.spC (.spT (.lf 10760622 10760622) (.lf 11514431 12480965)) (.spT (.lf 10744897 10744897) (.lf 11503192 12464106))) (.lf 17159160 17159160))) (.spC (.spT (.lf 22320498 22320498) (.lf 23780002 25824281)) (.spT (.lf 22284288 22284288) (.lf 23745236 25777926)))) (.spT (.spC (.spT (.spC (.spT (.lf 10729240 10729240) (.lf 11486391 12446904)) (.spT (.lf 10713654 10713654) (.lf 11469574 12430086))) (.lf 17125344 17125344)) (.spT (.spC (.spT (.lf 10698136 10698136) (.lf 11452701 12412510)) (.spT (.lf 10682687 10682687) (.lf 11441517 12395734))) (.lf 17091865 17091865))) (.spC (.spT (.lf 22248468 22248468) (.lf 23698881 25732456)) (.spT (.lf 22213035 22213035) (.lf 23675783 25697808)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩) (by decide +kernel) c4_B1b_sub_82_p0 c4_B1b_sub_82_p1) c4_B1b_sub_82_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩) (by decide +kernel) c4_B1b_sub_82_p3 c4_B1b_sub_82_p4) c4_B1b_sub_82_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩) (by decide +kernel) c4_B1b_sub_82_p6 c4_B1b_sub_82_p7) c4_B1b_sub_82_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩) (by decide +kernel) c4_B1b_sub_82_p9 c4_B1b_sub_82_p10) c4_B1b_sub_82_p11)))

private theorem c4_B1b_sub_83_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10667306 10667306) (.lf 11431143 12384756)) (.spT (.lf 10651993 10651993) (.lf 11408816 12362430))) (.lf 17058719 17058719)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_83_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10636747 10636747) (.lf 11403120 12348660)) (.spT (.lf 10621568 10621568) (.lf 11386424 12331964))) (.lf 17025902 17025902)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_83_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22177982 22177982) (.lf 23646686 25659225)) (.spT (.lf 22143305 22143305) (.lf 23623594 25624586))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_83_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10606455 10606455) (.lf 11371308 12312804)) (.spT (.lf 10591408 10591408) (.lf 11354708 12301737))) (.lf 16993410 16993410)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_83_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10576427 10576427) (.lf 11341962 12282406)) (.spT (.lf 10561511 10561511) (.lf 11330875 12265776))) (.lf 16961238 16961238)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_83_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22108999 22108999) (.lf 23577510 25582035)) (.spT (.lf 22075060 22075060) (.lf 23554485 25535985))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_83_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10546660 10546660) (.lf 11317659 12250397)) (.spT (.lf 10531873 10531873) (.lf 11301129 12233867))) (.lf 16929382 16929382)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_83_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10517149 10517149) (.lf 11284684 12215483)) (.spT (.lf 10502490 10502490) (.lf 11273686 12204484))) (.lf 16897839 16897839)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_83_p8 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22041482 22041482) (.lf 23520043 25502498)) (.spT (.lf 22008262 22008262) (.lf 23497096 25468079))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_83_p9 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10487893 10487893) (.lf 11261176 12189017)) (.spT (.lf 10473359 10473359) (.lf 11250158 12166980))) (.lf 16866605 16866605)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_83_p10 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10458888 10458888) (.lf 11229782 12157965)) (.spT (.lf 10444479 10444479) (.lf 11218837 12141547))) (.lf 16835675 16835675)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_83_p11 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21975394 21975394) (.lf 23451237 25425729)) (.spT (.lf 21942875 21942875) (.lf 23428358 25391410))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_83 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10667306 10667306) (.lf 11431143 12384756)) (.spT (.lf 10651993 10651993) (.lf 11408816 12362430))) (.lf 17058719 17058719)) (.spT (.spC (.spT (.lf 10636747 10636747) (.lf 11403120 12348660)) (.spT (.lf 10621568 10621568) (.lf 11386424 12331964))) (.lf 17025902 17025902))) (.spC (.spT (.lf 22177982 22177982) (.lf 23646686 25659225)) (.spT (.lf 22143305 22143305) (.lf 23623594 25624586)))) (.spT (.spC (.spT (.spC (.spT (.lf 10606455 10606455) (.lf 11371308 12312804)) (.spT (.lf 10591408 10591408) (.lf 11354708 12301737))) (.lf 16993410 16993410)) (.spT (.spC (.spT (.lf 10576427 10576427) (.lf 11341962 12282406)) (.spT (.lf 10561511 10561511) (.lf 11330875 12265776))) (.lf 16961238 16961238))) (.spC (.spT (.lf 22108999 22108999) (.lf 23577510 25582035)) (.spT (.lf 22075060 22075060) (.lf 23554485 25535985))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10546660 10546660) (.lf 11317659 12250397)) (.spT (.lf 10531873 10531873) (.lf 11301129 12233867))) (.lf 16929382 16929382)) (.spT (.spC (.spT (.lf 10517149 10517149) (.lf 11284684 12215483)) (.spT (.lf 10502490 10502490) (.lf 11273686 12204484))) (.lf 16897839 16897839))) (.spC (.spT (.lf 22041482 22041482) (.lf 23520043 25502498)) (.spT (.lf 22008262 22008262) (.lf 23497096 25468079)))) (.spT (.spC (.spT (.spC (.spT (.lf 10487893 10487893) (.lf 11261176 12189017)) (.spT (.lf 10473359 10473359) (.lf 11250158 12166980))) (.lf 16866605 16866605)) (.spT (.spC (.spT (.lf 10458888 10458888) (.lf 11229782 12157965)) (.spT (.lf 10444479 10444479) (.lf 11218837 12141547))) (.lf 16835675 16835675))) (.spC (.spT (.lf 21975394 21975394) (.lf 23451237 25425729)) (.spT (.lf 21942875 21942875) (.lf 23428358 25391410)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩) (by decide +kernel) c4_B1b_sub_83_p0 c4_B1b_sub_83_p1) c4_B1b_sub_83_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩) (by decide +kernel) c4_B1b_sub_83_p3 c4_B1b_sub_83_p4) c4_B1b_sub_83_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩) (by decide +kernel) c4_B1b_sub_83_p6 c4_B1b_sub_83_p7) c4_B1b_sub_83_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩) (by decide +kernel) c4_B1b_sub_83_p9 c4_B1b_sub_83_p10) c4_B1b_sub_83_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11195618 11195618) (.lf 11928969 12964030)) (.spT (.lf 11177902 11177902) (.lf 11911529 12940777))) (.lf 17631595 17631595)) (.spT (.spC (.spT (.lf 11160268 11160268) (.lf 11888233 12912216)) (.spT (.lf 11142718 11142718) (.lf 11876635 12900618))) (.lf 17592960 17592960))) (.spC (.spT (.lf 22787471 22787471) (.lf 24209126 26346840)) (.spT (.lf 22746142 22746142) (.lf 24173715 26299625)))) (.spT (.spC (.spT (.spC (.spT (.lf 11125249 11125249) (.lf 11859294 12880605)) (.spT (.lf 11107862 11107862) (.lf 11841931 12863242))) (.lf 17554727 17554727)) (.spT (.spC (.spT (.lf 11090556 11090556) (.lf 11830313 12845146)) (.spT (.lf 11073330 11073330) (.lf 11812991 12822051))) (.lf 17516890 17516890))) (.spC (.spT (.lf 22705273 22705273) (.lf 24126501 26253058)) (.spT (.lf 22664856 22664856) (.lf 24091228 26206028))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11056185 11056185) (.lf 11797057 12804823)) (.spT (.lf 11039118 11039118) (.lf 11779776 12787542))) (.lf 17479444 17479444)) (.spT (.spC (.spT (.lf 11022131 11022131) (.lf 11762593 12770873)) (.spT (.lf 11005221 11005221) (.lf 11745355 12747888))) (.lf 17442383 17442383))) (.spC (.spT (.lf 22624886 22624886) (.lf 24057948 26164231)) (.spT (.lf 22585356 22585356) (.lf 24022741 26117288)))) (.spT (.spC (.spT (.spC (.spT (.lf 10988389 10988389) (.lf 11733915 12732370)) (.spT (.lf 10971635 10971635) (.lf 11710975 12709430))) (.lf 17405702 17405702)) (.spT (.spC (.spT (.lf 10954957 10954957) (.lf 11699606 12694151)) (.spT (.lf 10938356 10938356) (.lf 11688169 12676996))) (.lf 17369396 17369396))) (.spC (.spT (.lf 22546261 22546261) (.lf 23975919 26062028)) (.spT (.lf 22507595 22507595) (.lf 23952528 26026942)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10921830 10921830) (.lf 11671154 12661425)) (.spT (.lf 10905379 10905379) (.lf 11654032 12638596))) (.lf 17333460 17333460)) (.spT (.spC (.spT (.lf 10889003 10889003) (.lf 11644458 12627021)) (.spT (.lf 10872701 10872701) (.lf 11621781 12604344))) (.lf 17297889 17297889))) (.spC (.spT (.lf 22469352 22469352) (.lf 23908091 25983083)) (.spT (.lf 22431526 22431526) (.lf 23884755 25948079)))) (.spT (.spC (.spT (.spC (.spT (.lf 10856472 10856472) (.lf 11604749 12584514)) (.spT (.lf 10840317 10840317) (.lf 11593438 12573203))) (.lf 17262678 17262678)) (.spT (.spC (.spT (.lf 10824235 10824235) (.lf 11582083 12555394)) (.spT (.lf 10808224 10808224) (.lf 11559506 12532816))) (.lf 17227823 17227823))) (.spC (.spT (.lf 22394112 22394112) (.lf 23838122 25904697)) (.spT (.lf 22357104 22357104) (.lf 23803237 25858183))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10792286 10792286) (.lf 11548231 12516881)) (.spT (.lf 10776419 10776419) (.lf 11531348 12499998))) (.lf 17193318 17193318)) (.spT (.spC (.spT (.lf 10760622 10760622) (.lf 11514431 12480965)) (.spT (.lf 10744897 10744897) (.lf 11503192 12464106))) (.lf 17159160 17159160))) (.spC (.spT (.lf 22320498 22320498) (.lf 23780002 25824281)) (.spT (.lf 22284288 22284288) (.lf 23745236 25777926)))) (.spT (.spC (.spT (.spC (.spT (.lf 10729240 10729240) (.lf 11486391 12446904)) (.spT (.lf 10713654 10713654) (.lf 11469574 12430086))) (.lf 17125344 17125344)) (.spT (.spC (.spT (.lf 10698136 10698136) (.lf 11452701 12412510)) (.spT (.lf 10682687 10682687) (.lf 11441517 12395734))) (.lf 17091865 17091865))) (.spC (.spT (.lf 22248468 22248468) (.lf 23698881 25732456)) (.spT (.lf 22213035 22213035) (.lf 23675783 25697808)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10667306 10667306) (.lf 11431143 12384756)) (.spT (.lf 10651993 10651993) (.lf 11408816 12362430))) (.lf 17058719 17058719)) (.spT (.spC (.spT (.lf 10636747 10636747) (.lf 11403120 12348660)) (.spT (.lf 10621568 10621568) (.lf 11386424 12331964))) (.lf 17025902 17025902))) (.spC (.spT (.lf 22177982 22177982) (.lf 23646686 25659225)) (.spT (.lf 22143305 22143305) (.lf 23623594 25624586)))) (.spT (.spC (.spT (.spC (.spT (.lf 10606455 10606455) (.lf 11371308 12312804)) (.spT (.lf 10591408 10591408) (.lf 11354708 12301737))) (.lf 16993410 16993410)) (.spT (.spC (.spT (.lf 10576427 10576427) (.lf 11341962 12282406)) (.spT (.lf 10561511 10561511) (.lf 11330875 12265776))) (.lf 16961238 16961238))) (.spC (.spT (.lf 22108999 22108999) (.lf 23577510 25582035)) (.spT (.lf 22075060 22075060) (.lf 23554485 25535985))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10546660 10546660) (.lf 11317659 12250397)) (.spT (.lf 10531873 10531873) (.lf 11301129 12233867))) (.lf 16929382 16929382)) (.spT (.spC (.spT (.lf 10517149 10517149) (.lf 11284684 12215483)) (.spT (.lf 10502490 10502490) (.lf 11273686 12204484))) (.lf 16897839 16897839))) (.spC (.spT (.lf 22041482 22041482) (.lf 23520043 25502498)) (.spT (.lf 22008262 22008262) (.lf 23497096 25468079)))) (.spT (.spC (.spT (.spC (.spT (.lf 10487893 10487893) (.lf 11261176 12189017)) (.spT (.lf 10473359 10473359) (.lf 11250158 12166980))) (.lf 16866605 16866605)) (.spT (.spC (.spT (.lf 10458888 10458888) (.lf 11229782 12157965)) (.spT (.lf 10444479 10444479) (.lf 11218837 12141547))) (.lf 16835675 16835675))) (.spC (.spT (.lf 21975394 21975394) (.lf 23451237 25425729)) (.spT (.lf 21942875 21942875) (.lf 23428358 25391410)))))) = true) :=
  ⟨c4_B1b_sub_81, c4_B1b_sub_82, c4_B1b_sub_83⟩
