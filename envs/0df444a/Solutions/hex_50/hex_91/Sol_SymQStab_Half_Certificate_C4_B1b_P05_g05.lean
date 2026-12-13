-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P05_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:46:50.373727+00:00
-- url     : https://prove2.me/submissions/f4d0ea77-569b-42fb-a548-f93d28b17cc1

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

private theorem c4_B1b_sub_106_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12856587 12856587) (.lf 13641340 14514082)) (.spT (.lf 12846260 12846260) (.lf 13634673 14507414))) (.lf 19252682 19252682)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_106_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12835963 12835963) (.lf 13628018 14493053)) (.spT (.lf 12825697 12825697) (.lf 13621358 14486392))) (.lf 19233856 19233856)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_106_p2 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24373691 24373691) (.lf 25983916 27668397)) (.spT (.lf 24356280 24356280) (.lf 25971235 27655716))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_106_p3 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12815461 12815461) (.lf 13610645 14473948)) (.spT (.lf 12805255 12805255) (.lf 13597341 14460643))) (.lf 19215169 19215169)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_106_p4 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12795079 12795079) (.lf 13590714 14454175)) (.spT (.lf 12784933 12784933) (.lf 13584069 14440883))) (.lf 19196620 19196620)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_106_p5 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24339022 24339022) (.lf 25958554 27640144)) (.spT (.lf 24321915 24321915) (.lf 25933228 27614819))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_106_p6 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12774817 12774817) (.lf 13573331 14429711)) (.spT (.lf 12764730 12764730) (.lf 13560050 14416430))) (.lf 19178208 19178208)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_106_p7 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12754674 12754674) (.lf 13553487 14410103)) (.spT (.lf 12744646 12744646) (.lf 13540226 14396841))) (.lf 19159930 19159930)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_106_p8 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24304958 24304958) (.lf 25923599 27596690)) (.spT (.lf 24288150 24288150) (.lf 25910941 27584032))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_106_p9 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12734649 12734649) (.lf 13540251 14388293)) (.spT (.lf 12724680 12724680) (.lf 13527003 14381668))) (.lf 19141788 19141788)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_106_p10 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12714740 12714740) (.lf 13517398 14360872)) (.spT (.lf 12704830 12704830) (.lf 13517398 14360872))) (.lf 19123778 19123778)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_106_p11 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24271489 24271489) (.lf 25898283 27560815)) (.spT (.lf 24254975 24254975) (.lf 25885637 27548170))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_106 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12856587 12856587) (.lf 13641340 14514082)) (.spT (.lf 12846260 12846260) (.lf 13634673 14507414))) (.lf 19252682 19252682)) (.spT (.spC (.spT (.lf 12835963 12835963) (.lf 13628018 14493053)) (.spT (.lf 12825697 12825697) (.lf 13621358 14486392))) (.lf 19233856 19233856))) (.spC (.spT (.lf 24373691 24373691) (.lf 25983916 27668397)) (.spT (.lf 24356280 24356280) (.lf 25971235 27655716)))) (.spT (.spC (.spT (.spC (.spT (.lf 12815461 12815461) (.lf 13610645 14473948)) (.spT (.lf 12805255 12805255) (.lf 13597341 14460643))) (.lf 19215169 19215169)) (.spT (.spC (.spT (.lf 12795079 12795079) (.lf 13590714 14454175)) (.spT (.lf 12784933 12784933) (.lf 13584069 14440883))) (.lf 19196620 19196620))) (.spC (.spT (.lf 24339022 24339022) (.lf 25958554 27640144)) (.spT (.lf 24321915 24321915) (.lf 25933228 27614819))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12774817 12774817) (.lf 13573331 14429711)) (.spT (.lf 12764730 12764730) (.lf 13560050 14416430))) (.lf 19178208 19178208)) (.spT (.spC (.spT (.lf 12754674 12754674) (.lf 13553487 14410103)) (.spT (.lf 12744646 12744646) (.lf 13540226 14396841))) (.lf 19159930 19159930))) (.spC (.spT (.lf 24304958 24304958) (.lf 25923599 27596690)) (.spT (.lf 24288150 24288150) (.lf 25910941 27584032)))) (.spT (.spC (.spT (.spC (.spT (.lf 12734649 12734649) (.lf 13540251 14388293)) (.spT (.lf 12724680 12724680) (.lf 13527003 14381668))) (.lf 19141788 19141788)) (.spT (.spC (.spT (.lf 12714740 12714740) (.lf 13517398 14360872)) (.spT (.lf 12704830 12704830) (.lf 13517398 14360872))) (.lf 19123778 19123778))) (.spC (.spT (.lf 24271489 24271489) (.lf 25898283 27560815)) (.spT (.lf 24254975 24254975) (.lf 25885637 27548170)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩) (by decide +kernel) c4_B1b_sub_106_p0 c4_B1b_sub_106_p1) c4_B1b_sub_106_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩) (by decide +kernel) c4_B1b_sub_106_p3 c4_B1b_sub_106_p4) c4_B1b_sub_106_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩) (by decide +kernel) c4_B1b_sub_106_p6 c4_B1b_sub_106_p7) c4_B1b_sub_106_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩) (by decide +kernel) c4_B1b_sub_106_p9 c4_B1b_sub_106_p10) c4_B1b_sub_106_p11)))

private theorem c4_B1b_sub_107_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12694948 12694948) (.lf 13502606 14346264)) (.spT (.lf 12685096 12685096) (.lf 13489445 14333103))) (.lf 19105901 19105901)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_107_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12675272 12675272) (.lf 13482875 14326773)) (.spT (.lf 12665476 12665476) (.lf 13469733 14313631))) (.lf 19088155 19088155)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_107_p2 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24238607 24238607) (.lf 25873102 27524949)) (.spT (.lf 24222383 24222383) (.lf 25860475 27512321))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_107_p3 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12655709 12655709) (.lf 13463143 14310517)) (.spT (.lf 12645970 12645970) (.lf 13463143 14297382))) (.lf 19070540 19070540)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_107_p4 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12636260 12636260) (.lf 13450021 14283213)) (.spT (.lf 12626578 12626578) (.lf 13436900 14276652))) (.lf 19053054 19053054)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_107_p5 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24206303 24206303) (.lf 25847848 27489012)) (.spT (.lf 24190365 24190365) (.lf 25835239 27476404))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_107_p6 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12616923 12616923) (.lf 13430326 14262268)) (.spT (.lf 12607297 12607297) (.lf 13423774 14255717))) (.lf 19035696 19035696)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_107_p7 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12597699 12597699) (.lf 13417223 14246167)) (.spT (.lf 12588128 12588128) (.lf 13404133 14233077))) (.lf 19018466 19018466)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_107_p8 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24174568 24174568) (.lf 25812941 27453622)) (.spT (.lf 24158911 24158911) (.lf 25812941 27441012))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_107_p9 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12578584 12578584) (.lf 13391043 14224726)) (.spT (.lf 12569069 12569069) (.lf 13384504 14211649))) (.lf 19001362 19001362)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_107_p10 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12559580 12559580) (.lf 13377972 14205273)) (.spT (.lf 12550119 12550119) (.lf 13364908 14192208))) (.lf 18984384 18984384)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_107_p11 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24143393 24143393) (.lf 25787739 27417765)) (.spT (.lf 24128014 24128014) (.lf 25775147 27405173))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_107 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12694948 12694948) (.lf 13502606 14346264)) (.spT (.lf 12685096 12685096) (.lf 13489445 14333103))) (.lf 19105901 19105901)) (.spT (.spC (.spT (.lf 12675272 12675272) (.lf 13482875 14326773)) (.spT (.lf 12665476 12665476) (.lf 13469733 14313631))) (.lf 19088155 19088155))) (.spC (.spT (.lf 24238607 24238607) (.lf 25873102 27524949)) (.spT (.lf 24222383 24222383) (.lf 25860475 27512321)))) (.spT (.spC (.spT (.spC (.spT (.lf 12655709 12655709) (.lf 13463143 14310517)) (.spT (.lf 12645970 12645970) (.lf 13463143 14297382))) (.lf 19070540 19070540)) (.spT (.spC (.spT (.lf 12636260 12636260) (.lf 13450021 14283213)) (.spT (.lf 12626578 12626578) (.lf 13436900 14276652))) (.lf 19053054 19053054))) (.spC (.spT (.lf 24206303 24206303) (.lf 25847848 27489012)) (.spT (.lf 24190365 24190365) (.lf 25835239 27476404))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12616923 12616923) (.lf 13430326 14262268)) (.spT (.lf 12607297 12607297) (.lf 13423774 14255717))) (.lf 19035696 19035696)) (.spT (.spC (.spT (.lf 12597699 12597699) (.lf 13417223 14246167)) (.spT (.lf 12588128 12588128) (.lf 13404133 14233077))) (.lf 19018466 19018466))) (.spC (.spT (.lf 24174568 24174568) (.lf 25812941 27453622)) (.spT (.lf 24158911 24158911) (.lf 25812941 27441012)))) (.spT (.spC (.spT (.spC (.spT (.lf 12578584 12578584) (.lf 13391043 14224726)) (.spT (.lf 12569069 12569069) (.lf 13384504 14211649))) (.lf 19001362 19001362)) (.spT (.spC (.spT (.lf 12559580 12559580) (.lf 13377972 14205273)) (.spT (.lf 12550119 12550119) (.lf 13364908 14192208))) (.lf 18984384 18984384))) (.spC (.spT (.lf 24143393 24143393) (.lf 25787739 27417765)) (.spT (.lf 24128014 24128014) (.lf 25775147 27405173)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩) (by decide +kernel) c4_B1b_sub_107_p0 c4_B1b_sub_107_p1) c4_B1b_sub_107_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩) (by decide +kernel) c4_B1b_sub_107_p3 c4_B1b_sub_107_p4) c4_B1b_sub_107_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩) (by decide +kernel) c4_B1b_sub_107_p6 c4_B1b_sub_107_p7) c4_B1b_sub_107_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩) (by decide +kernel) c4_B1b_sub_107_p9 c4_B1b_sub_107_p10) c4_B1b_sub_107_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12856587 12856587) (.lf 13641340 14514082)) (.spT (.lf 12846260 12846260) (.lf 13634673 14507414))) (.lf 19252682 19252682)) (.spT (.spC (.spT (.lf 12835963 12835963) (.lf 13628018 14493053)) (.spT (.lf 12825697 12825697) (.lf 13621358 14486392))) (.lf 19233856 19233856))) (.spC (.spT (.lf 24373691 24373691) (.lf 25983916 27668397)) (.spT (.lf 24356280 24356280) (.lf 25971235 27655716)))) (.spT (.spC (.spT (.spC (.spT (.lf 12815461 12815461) (.lf 13610645 14473948)) (.spT (.lf 12805255 12805255) (.lf 13597341 14460643))) (.lf 19215169 19215169)) (.spT (.spC (.spT (.lf 12795079 12795079) (.lf 13590714 14454175)) (.spT (.lf 12784933 12784933) (.lf 13584069 14440883))) (.lf 19196620 19196620))) (.spC (.spT (.lf 24339022 24339022) (.lf 25958554 27640144)) (.spT (.lf 24321915 24321915) (.lf 25933228 27614819))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12774817 12774817) (.lf 13573331 14429711)) (.spT (.lf 12764730 12764730) (.lf 13560050 14416430))) (.lf 19178208 19178208)) (.spT (.spC (.spT (.lf 12754674 12754674) (.lf 13553487 14410103)) (.spT (.lf 12744646 12744646) (.lf 13540226 14396841))) (.lf 19159930 19159930))) (.spC (.spT (.lf 24304958 24304958) (.lf 25923599 27596690)) (.spT (.lf 24288150 24288150) (.lf 25910941 27584032)))) (.spT (.spC (.spT (.spC (.spT (.lf 12734649 12734649) (.lf 13540251 14388293)) (.spT (.lf 12724680 12724680) (.lf 13527003 14381668))) (.lf 19141788 19141788)) (.spT (.spC (.spT (.lf 12714740 12714740) (.lf 13517398 14360872)) (.spT (.lf 12704830 12704830) (.lf 13517398 14360872))) (.lf 19123778 19123778))) (.spC (.spT (.lf 24271489 24271489) (.lf 25898283 27560815)) (.spT (.lf 24254975 24254975) (.lf 25885637 27548170)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12694948 12694948) (.lf 13502606 14346264)) (.spT (.lf 12685096 12685096) (.lf 13489445 14333103))) (.lf 19105901 19105901)) (.spT (.spC (.spT (.lf 12675272 12675272) (.lf 13482875 14326773)) (.spT (.lf 12665476 12665476) (.lf 13469733 14313631))) (.lf 19088155 19088155))) (.spC (.spT (.lf 24238607 24238607) (.lf 25873102 27524949)) (.spT (.lf 24222383 24222383) (.lf 25860475 27512321)))) (.spT (.spC (.spT (.spC (.spT (.lf 12655709 12655709) (.lf 13463143 14310517)) (.spT (.lf 12645970 12645970) (.lf 13463143 14297382))) (.lf 19070540 19070540)) (.spT (.spC (.spT (.lf 12636260 12636260) (.lf 13450021 14283213)) (.spT (.lf 12626578 12626578) (.lf 13436900 14276652))) (.lf 19053054 19053054))) (.spC (.spT (.lf 24206303 24206303) (.lf 25847848 27489012)) (.spT (.lf 24190365 24190365) (.lf 25835239 27476404))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12616923 12616923) (.lf 13430326 14262268)) (.spT (.lf 12607297 12607297) (.lf 13423774 14255717))) (.lf 19035696 19035696)) (.spT (.spC (.spT (.lf 12597699 12597699) (.lf 13417223 14246167)) (.spT (.lf 12588128 12588128) (.lf 13404133 14233077))) (.lf 19018466 19018466))) (.spC (.spT (.lf 24174568 24174568) (.lf 25812941 27453622)) (.spT (.lf 24158911 24158911) (.lf 25812941 27441012)))) (.spT (.spC (.spT (.spC (.spT (.lf 12578584 12578584) (.lf 13391043 14224726)) (.spT (.lf 12569069 12569069) (.lf 13384504 14211649))) (.lf 19001362 19001362)) (.spT (.spC (.spT (.lf 12559580 12559580) (.lf 13377972 14205273)) (.spT (.lf 12550119 12550119) (.lf 13364908 14192208))) (.lf 18984384 18984384))) (.spC (.spT (.lf 24143393 24143393) (.lf 25787739 27417765)) (.spT (.lf 24128014 24128014) (.lf 25775147 27405173)))))) = true) :=
  ⟨c4_B1b_sub_106, c4_B1b_sub_107⟩
