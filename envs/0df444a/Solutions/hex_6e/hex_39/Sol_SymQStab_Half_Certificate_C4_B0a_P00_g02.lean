-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P00_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:34:24.765435+00:00
-- url     : https://prove2.me/submissions/ccb6c954-cc5c-4039-a45a-51d111043bb6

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

private theorem c4_B0a_sub_6_p0 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10132023 10132023) (.lf 12165864 12204358)) (.spT (.lf 10098820 10098820) (.lf 12136206 12174700))) (.lf 20389181 20389181)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_6_p1 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10065921 10065921) (.lf 12098602 12141118)) (.spT (.lf 10033321 10033321) (.lf 12069122 12111638))) (.lf 20328996 20328996)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_6_p2 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10001017 10001017) (.lf 12039728 12076502)) (.spT (.lf 9969003 9969003) (.lf 12004490 12047137))) (.lf 20270017 20270017)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_6_p3 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9937278 9937278) (.lf 11973065 12015784)) (.spT (.lf 9905835 9905835) (.lf 11943876 11980758))) (.lf 20212211 20212211)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_6_p4 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 9866943 9903947) (.lf 9866943 9903947)) (.lf 11914799 11951803)) (.spT (.spC (.lf 9819651 9856655) (.lf 9819651 9856655)) (.lf 11885724 11922728))) (.lf 20155546 20155546)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_6_p5 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 9793878 9831003) (.spT (.lf 8775429 8775429) (.lf 9789096 9821439))) (.lf 11854528 11891654)) (.spT (.spC (.lf 9746917 9784042) (.spT (.lf 8744867 8744867) (.lf 9756435 9793561))) (.lf 11825643 11862768))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_6_p6 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 20099991 20099991) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_6_p7 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423208239446940852778692845240320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8729685 8729685) (.lf 9742180 9774664)) (.spT (.lf 8714568 8714568) (.lf 9727937 9760421))) (.lf 11796856 11834087)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_6_p8 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208239446940852778692845240320, 0, true⟩ ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8699517 8699517) (.lf 9708935 9746167)) (.spT (.lf 8684530 8684530) (.lf 9699463 9731959))) (.lf 11768069 11805301)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_6_p9 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 20045517 20045517) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_6_p10 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423208244282644131237209544065024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8669608 8669608) (.lf 9686102 9716380)) (.spT (.lf 8654749 8654749) (.lf 9671934 9702213))) (.lf 11734669 11774393)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_6_p11 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208244282644131237209544065024, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8639954 8639954) (.lf 9657836 9688137)) (.spT (.lf 8625223 8625223) (.lf 9643702 9674003))) (.lf 11706132 11745855)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_6_p12 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 19914608 20044716) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_6 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10132023 10132023) (.lf 12165864 12204358)) (.spT (.lf 10098820 10098820) (.lf 12136206 12174700))) (.lf 20389181 20389181)) (.spT (.spC (.spT (.lf 10065921 10065921) (.lf 12098602 12141118)) (.spT (.lf 10033321 10033321) (.lf 12069122 12111638))) (.lf 20328996 20328996))) (.spC (.spT (.spC (.spT (.lf 10001017 10001017) (.lf 12039728 12076502)) (.spT (.lf 9969003 9969003) (.lf 12004490 12047137))) (.lf 20270017 20270017)) (.spT (.spC (.spT (.lf 9937278 9937278) (.lf 11973065 12015784)) (.spT (.lf 9905835 9905835) (.lf 11943876 11980758))) (.lf 20212211 20212211)))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 9866943 9903947) (.lf 9866943 9903947)) (.lf 11914799 11951803)) (.spT (.spC (.lf 9819651 9856655) (.lf 9819651 9856655)) (.lf 11885724 11922728))) (.lf 20155546 20155546)) (.spT (.spC (.spT (.spC (.lf 9793878 9831003) (.spT (.lf 8775429 8775429) (.lf 9789096 9821439))) (.lf 11854528 11891654)) (.spT (.spC (.lf 9746917 9784042) (.spT (.lf 8744867 8744867) (.lf 9756435 9793561))) (.lf 11825643 11862768))) (.lf 20099991 20099991))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8729685 8729685) (.lf 9742180 9774664)) (.spT (.lf 8714568 8714568) (.lf 9727937 9760421))) (.lf 11796856 11834087)) (.spT (.spC (.spT (.lf 8699517 8699517) (.lf 9708935 9746167)) (.spT (.lf 8684530 8684530) (.lf 9699463 9731959))) (.lf 11768069 11805301))) (.lf 20045517 20045517)) (.spT (.spC (.spT (.spC (.spT (.lf 8669608 8669608) (.lf 9686102 9716380)) (.spT (.lf 8654749 8654749) (.lf 9671934 9702213))) (.lf 11734669 11774393)) (.spT (.spC (.spT (.lf 8639954 8639954) (.lf 9657836 9688137)) (.spT (.lf 8625223 8625223) (.lf 9643702 9674003))) (.lf 11706132 11745855))) (.lf 19914608 20044716))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩) (by decide +kernel) c4_B0a_sub_6_p0 c4_B0a_sub_6_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩) (by decide +kernel) c4_B0a_sub_6_p2 c4_B0a_sub_6_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩) (by decide +kernel) c4_B0a_sub_6_p4 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0a_sub_6_p5 c4_B0a_sub_6_p6)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208239446940852778692845240320, 0, true⟩) (by decide +kernel) c4_B0a_sub_6_p7 c4_B0a_sub_6_p8) c4_B0a_sub_6_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208244282644131237209544065024, 0, true⟩) (by decide +kernel) c4_B0a_sub_6_p10 c4_B0a_sub_6_p11) c4_B0a_sub_6_p12))))

private theorem c4_B0a_sub_7_p0 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208249118347409695726242889728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8610554 8610554) (.lf 9624839 9655471)) (.spT (.lf 8595947 8595947) (.lf 9610740 9641373))) (.lf 11677530 11717561)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_7_p1 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208249118347409695726242889728, 0, true⟩ ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8581402 8581402) (.lf 9596710 9627365)) (.spT (.lf 8566918 8566918) (.lf 9582645 9613301))) (.lf 11649090 11689121)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_7_p2 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 19908232 19976704) (.lf 19908232 19976704)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_7_p3 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423208253954050688154242941714432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8552496 8552496) (.lf 9568636 9597041)) (.spT (.lf 8538134 8538134) (.lf 9559282 9587688))) (.lf 11620688 11658448)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_7_p4 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208253954050688154242941714432, 0, true⟩ ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8523833 8523833) (.lf 9541305 9569751)) (.spT (.lf 8509591 8509591) (.lf 9527335 9555781))) (.lf 11598014 11635773)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_7_p5 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 19840319 19970216) (.lf 19820944 19931466)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_7_p6 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423208258789753966612759640539136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8495410 8495410) (.lf 9513413 9541986)) (.spT (.lf 8481287 8481287) (.lf 9499477 9528051))) (.lf 11569756 11607620)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_7_p7 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208258789753966612759640539136, 0, true⟩ ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8467223 8467223) (.lf 9485541 9514142)) (.spT (.lf 8453218 8453218) (.lf 9471646 9500247))) (.lf 13626214 13626214)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_7_p8 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 19772652 19902339) (.spT (.lf 17759014 17759014) (.lf 19772652 19883030))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_7_p9 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423208263625457245071276339363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8439270 8439270) (.lf 9456446 9485188)) (.spT (.lf 8425381 8425381) (.lf 9442607 9471350))) (.lf 13599753 13599753)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_7_p10 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208263625457245071276339363840, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8411548 8411548) (.lf 9428791 9457556)) (.spT (.lf 8397773 8397773) (.lf 9414986 9443751))) (.lf 13573524 13573524)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_7_p11 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 17733701 17733701) (.lf 19743655 19853890)) (.spT (.lf 17708620 17708620) (.lf 19724412 19825025))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_7 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8610554 8610554) (.lf 9624839 9655471)) (.spT (.lf 8595947 8595947) (.lf 9610740 9641373))) (.lf 11677530 11717561)) (.spT (.spC (.spT (.lf 8581402 8581402) (.lf 9596710 9627365)) (.spT (.lf 8566918 8566918) (.lf 9582645 9613301))) (.lf 11649090 11689121))) (.spC (.lf 19908232 19976704) (.lf 19908232 19976704))) (.spT (.spC (.spT (.spC (.spT (.lf 8552496 8552496) (.lf 9568636 9597041)) (.spT (.lf 8538134 8538134) (.lf 9559282 9587688))) (.lf 11620688 11658448)) (.spT (.spC (.spT (.lf 8523833 8523833) (.lf 9541305 9569751)) (.spT (.lf 8509591 8509591) (.lf 9527335 9555781))) (.lf 11598014 11635773))) (.spC (.lf 19840319 19970216) (.lf 19820944 19931466)))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8495410 8495410) (.lf 9513413 9541986)) (.spT (.lf 8481287 8481287) (.lf 9499477 9528051))) (.lf 11569756 11607620)) (.spT (.spC (.spT (.lf 8467223 8467223) (.lf 9485541 9514142)) (.spT (.lf 8453218 8453218) (.lf 9471646 9500247))) (.lf 13626214 13626214))) (.spC (.lf 19772652 19902339) (.spT (.lf 17759014 17759014) (.lf 19772652 19883030)))) (.spT (.spC (.spT (.spC (.spT (.lf 8439270 8439270) (.lf 9456446 9485188)) (.spT (.lf 8425381 8425381) (.lf 9442607 9471350))) (.lf 13599753 13599753)) (.spT (.spC (.spT (.lf 8411548 8411548) (.lf 9428791 9457556)) (.spT (.lf 8397773 8397773) (.lf 9414986 9443751))) (.lf 13573524 13573524))) (.spC (.spT (.lf 17733701 17733701) (.lf 19743655 19853890)) (.spT (.lf 17708620 17708620) (.lf 19724412 19825025)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208249118347409695726242889728, 0, true⟩) (by decide +kernel) c4_B0a_sub_7_p0 c4_B0a_sub_7_p1) c4_B0a_sub_7_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208253954050688154242941714432, 0, true⟩) (by decide +kernel) c4_B0a_sub_7_p3 c4_B0a_sub_7_p4) c4_B0a_sub_7_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208258789753966612759640539136, 0, true⟩) (by decide +kernel) c4_B0a_sub_7_p6 c4_B0a_sub_7_p7) c4_B0a_sub_7_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208263625457245071276339363840, 0, true⟩) (by decide +kernel) c4_B0a_sub_7_p9 c4_B0a_sub_7_p10) c4_B0a_sub_7_p11)))

private theorem c4_B0a_sub_8_p0 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208268461160523529793038188544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8384055 8384055) (.lf 9402560 9432463)) (.spT (.lf 8370392 8370392) (.lf 9388787 9418689))) (.lf 13547522 13547522)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_8_p1 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208268461160523529793038188544, 0, true⟩ ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8356786 8356786) (.lf 9375571 9405495)) (.spT (.lf 8343235 8343235) (.lf 9361864 9391788))) (.lf 13521747 13521747)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_8_p2 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 17683767 17683767) (.lf 19708470 19810935)) (.spT (.lf 17659141 17659141) (.lf 19669977 19772442))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_8_p3 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423208273296863801988309737013248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8329739 8329739) (.lf 9349435 9379960)) (.spT (.lf 8316299 8316299) (.lf 9335760 9366285))) (.lf 13496193 13496193)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_8_p4 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208273296863801988309737013248, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8302913 8302913) (.lf 9322094 9352627)) (.spT (.lf 8289581 8289581) (.lf 9308445 9338978))) (.lf 13470860 13470860)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_8_p5 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 17634738 17634738) (.lf 19650829 19760741)) (.spT (.lf 17610556 17610556) (.lf 19631648 19731970))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_8_p6 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208278132567080446826435837952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8276303 8276303) (.lf 9295073 9324360)) (.spT (.lf 8263079 8263079) (.lf 9281464 9315287))) (.lf 13445744 13445744)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_8_p7 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208278132567080446826435837952, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8249908 8249908) (.lf 9272933 9302279)) (.spT (.lf 8236790 8236790) (.lf 9259383 9288728))) (.lf 13420842 13420842)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_8_p8 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 17586591 17586591) (.lf 19602905 19710640)) (.spT (.lf 17562842 17562842) (.lf 19593347 19691524))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_8_p9 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208282968270358905343134662656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8223724 8223724) (.lf 9241272 9276720)) (.spT (.lf 8210711 8210711) (.lf 9232256 9263196))) (.lf 13396152 13396152)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_8_p10 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208282968270358905343134662656, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8197750 8197750) (.lf 9218798 9249749)) (.spT (.lf 8184840 8184840) (.lf 9205307 9236258))) (.lf 13371671 13371671)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_8_p11 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 17539304 17539304) (.lf 19555060 19664688)) (.spT (.lf 17515977 17515977) (.lf 19536001 19636098))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_8 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8384055 8384055) (.lf 9402560 9432463)) (.spT (.lf 8370392 8370392) (.lf 9388787 9418689))) (.lf 13547522 13547522)) (.spT (.spC (.spT (.lf 8356786 8356786) (.lf 9375571 9405495)) (.spT (.lf 8343235 8343235) (.lf 9361864 9391788))) (.lf 13521747 13521747))) (.spC (.spT (.lf 17683767 17683767) (.lf 19708470 19810935)) (.spT (.lf 17659141 17659141) (.lf 19669977 19772442)))) (.spT (.spC (.spT (.spC (.spT (.lf 8329739 8329739) (.lf 9349435 9379960)) (.spT (.lf 8316299 8316299) (.lf 9335760 9366285))) (.lf 13496193 13496193)) (.spT (.spC (.spT (.lf 8302913 8302913) (.lf 9322094 9352627)) (.spT (.lf 8289581 8289581) (.lf 9308445 9338978))) (.lf 13470860 13470860))) (.spC (.spT (.lf 17634738 17634738) (.lf 19650829 19760741)) (.spT (.lf 17610556 17610556) (.lf 19631648 19731970))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8276303 8276303) (.lf 9295073 9324360)) (.spT (.lf 8263079 8263079) (.lf 9281464 9315287))) (.lf 13445744 13445744)) (.spT (.spC (.spT (.lf 8249908 8249908) (.lf 9272933 9302279)) (.spT (.lf 8236790 8236790) (.lf 9259383 9288728))) (.lf 13420842 13420842))) (.spC (.spT (.lf 17586591 17586591) (.lf 19602905 19710640)) (.spT (.lf 17562842 17562842) (.lf 19593347 19691524)))) (.spT (.spC (.spT (.spC (.spT (.lf 8223724 8223724) (.lf 9241272 9276720)) (.spT (.lf 8210711 8210711) (.lf 9232256 9263196))) (.lf 13396152 13396152)) (.spT (.spC (.spT (.lf 8197750 8197750) (.lf 9218798 9249749)) (.spT (.lf 8184840 8184840) (.lf 9205307 9236258))) (.lf 13371671 13371671))) (.spC (.spT (.lf 17539304 17539304) (.lf 19555060 19664688)) (.spT (.lf 17515977 17515977) (.lf 19536001 19636098)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208268461160523529793038188544, 0, true⟩) (by decide +kernel) c4_B0a_sub_8_p0 c4_B0a_sub_8_p1) c4_B0a_sub_8_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208273296863801988309737013248, 0, true⟩) (by decide +kernel) c4_B0a_sub_8_p3 c4_B0a_sub_8_p4) c4_B0a_sub_8_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208278132567080446826435837952, 0, true⟩) (by decide +kernel) c4_B0a_sub_8_p6 c4_B0a_sub_8_p7) c4_B0a_sub_8_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208282968270358905343134662656, 0, true⟩) (by decide +kernel) c4_B0a_sub_8_p9 c4_B0a_sub_8_p10) c4_B0a_sub_8_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10132023 10132023) (.lf 12165864 12204358)) (.spT (.lf 10098820 10098820) (.lf 12136206 12174700))) (.lf 20389181 20389181)) (.spT (.spC (.spT (.lf 10065921 10065921) (.lf 12098602 12141118)) (.spT (.lf 10033321 10033321) (.lf 12069122 12111638))) (.lf 20328996 20328996))) (.spC (.spT (.spC (.spT (.lf 10001017 10001017) (.lf 12039728 12076502)) (.spT (.lf 9969003 9969003) (.lf 12004490 12047137))) (.lf 20270017 20270017)) (.spT (.spC (.spT (.lf 9937278 9937278) (.lf 11973065 12015784)) (.spT (.lf 9905835 9905835) (.lf 11943876 11980758))) (.lf 20212211 20212211)))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 9866943 9903947) (.lf 9866943 9903947)) (.lf 11914799 11951803)) (.spT (.spC (.lf 9819651 9856655) (.lf 9819651 9856655)) (.lf 11885724 11922728))) (.lf 20155546 20155546)) (.spT (.spC (.spT (.spC (.lf 9793878 9831003) (.spT (.lf 8775429 8775429) (.lf 9789096 9821439))) (.lf 11854528 11891654)) (.spT (.spC (.lf 9746917 9784042) (.spT (.lf 8744867 8744867) (.lf 9756435 9793561))) (.lf 11825643 11862768))) (.lf 20099991 20099991))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8729685 8729685) (.lf 9742180 9774664)) (.spT (.lf 8714568 8714568) (.lf 9727937 9760421))) (.lf 11796856 11834087)) (.spT (.spC (.spT (.lf 8699517 8699517) (.lf 9708935 9746167)) (.spT (.lf 8684530 8684530) (.lf 9699463 9731959))) (.lf 11768069 11805301))) (.lf 20045517 20045517)) (.spT (.spC (.spT (.spC (.spT (.lf 8669608 8669608) (.lf 9686102 9716380)) (.spT (.lf 8654749 8654749) (.lf 9671934 9702213))) (.lf 11734669 11774393)) (.spT (.spC (.spT (.lf 8639954 8639954) (.lf 9657836 9688137)) (.spT (.lf 8625223 8625223) (.lf 9643702 9674003))) (.lf 11706132 11745855))) (.lf 19914608 20044716))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8610554 8610554) (.lf 9624839 9655471)) (.spT (.lf 8595947 8595947) (.lf 9610740 9641373))) (.lf 11677530 11717561)) (.spT (.spC (.spT (.lf 8581402 8581402) (.lf 9596710 9627365)) (.spT (.lf 8566918 8566918) (.lf 9582645 9613301))) (.lf 11649090 11689121))) (.spC (.lf 19908232 19976704) (.lf 19908232 19976704))) (.spT (.spC (.spT (.spC (.spT (.lf 8552496 8552496) (.lf 9568636 9597041)) (.spT (.lf 8538134 8538134) (.lf 9559282 9587688))) (.lf 11620688 11658448)) (.spT (.spC (.spT (.lf 8523833 8523833) (.lf 9541305 9569751)) (.spT (.lf 8509591 8509591) (.lf 9527335 9555781))) (.lf 11598014 11635773))) (.spC (.lf 19840319 19970216) (.lf 19820944 19931466)))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8495410 8495410) (.lf 9513413 9541986)) (.spT (.lf 8481287 8481287) (.lf 9499477 9528051))) (.lf 11569756 11607620)) (.spT (.spC (.spT (.lf 8467223 8467223) (.lf 9485541 9514142)) (.spT (.lf 8453218 8453218) (.lf 9471646 9500247))) (.lf 13626214 13626214))) (.spC (.lf 19772652 19902339) (.spT (.lf 17759014 17759014) (.lf 19772652 19883030)))) (.spT (.spC (.spT (.spC (.spT (.lf 8439270 8439270) (.lf 9456446 9485188)) (.spT (.lf 8425381 8425381) (.lf 9442607 9471350))) (.lf 13599753 13599753)) (.spT (.spC (.spT (.lf 8411548 8411548) (.lf 9428791 9457556)) (.spT (.lf 8397773 8397773) (.lf 9414986 9443751))) (.lf 13573524 13573524))) (.spC (.spT (.lf 17733701 17733701) (.lf 19743655 19853890)) (.spT (.lf 17708620 17708620) (.lf 19724412 19825025)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8384055 8384055) (.lf 9402560 9432463)) (.spT (.lf 8370392 8370392) (.lf 9388787 9418689))) (.lf 13547522 13547522)) (.spT (.spC (.spT (.lf 8356786 8356786) (.lf 9375571 9405495)) (.spT (.lf 8343235 8343235) (.lf 9361864 9391788))) (.lf 13521747 13521747))) (.spC (.spT (.lf 17683767 17683767) (.lf 19708470 19810935)) (.spT (.lf 17659141 17659141) (.lf 19669977 19772442)))) (.spT (.spC (.spT (.spC (.spT (.lf 8329739 8329739) (.lf 9349435 9379960)) (.spT (.lf 8316299 8316299) (.lf 9335760 9366285))) (.lf 13496193 13496193)) (.spT (.spC (.spT (.lf 8302913 8302913) (.lf 9322094 9352627)) (.spT (.lf 8289581 8289581) (.lf 9308445 9338978))) (.lf 13470860 13470860))) (.spC (.spT (.lf 17634738 17634738) (.lf 19650829 19760741)) (.spT (.lf 17610556 17610556) (.lf 19631648 19731970))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8276303 8276303) (.lf 9295073 9324360)) (.spT (.lf 8263079 8263079) (.lf 9281464 9315287))) (.lf 13445744 13445744)) (.spT (.spC (.spT (.lf 8249908 8249908) (.lf 9272933 9302279)) (.spT (.lf 8236790 8236790) (.lf 9259383 9288728))) (.lf 13420842 13420842))) (.spC (.spT (.lf 17586591 17586591) (.lf 19602905 19710640)) (.spT (.lf 17562842 17562842) (.lf 19593347 19691524)))) (.spT (.spC (.spT (.spC (.spT (.lf 8223724 8223724) (.lf 9241272 9276720)) (.spT (.lf 8210711 8210711) (.lf 9232256 9263196))) (.lf 13396152 13396152)) (.spT (.spC (.spT (.lf 8197750 8197750) (.lf 9218798 9249749)) (.spT (.lf 8184840 8184840) (.lf 9205307 9236258))) (.lf 13371671 13371671))) (.spC (.spT (.lf 17539304 17539304) (.lf 19555060 19664688)) (.spT (.lf 17515977 17515977) (.lf 19536001 19636098)))))) = true) :=
  ⟨c4_B0a_sub_6, c4_B0a_sub_7, c4_B0a_sub_8⟩
