-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P05_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:46:09.624498+00:00
-- url     : https://prove2.me/submissions/00afbff6-a517-4b78-b162-9c924b3d4e3b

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

private theorem c4_B1b_sub_100_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219465532101794225209166790656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14011828 14011828) (.lf 14703436 15738788)) (.spT (.lf 13997875 13997875) (.lf 14689063 15724415))) (.lf 20344063 20344063)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_100_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219465532101794225209166790656, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13983968 13983968) (.lf 14674746 15709106)) (.spT (.lf 13970108 13970108) (.lf 14660387 15694747))) (.lf 20317026 20317026)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_100_p2 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25415436 25415436) (.lf 26871517 28816101)) (.spT (.lf 25389020 25389020) (.lf 26858389 28789847))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_100_p3 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219542903354249561476347985920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13956293 13956293) (.lf 14653271 15686210)) (.spT (.lf 13942523 13942523) (.lf 14638933 15671872))) (.lf 20290197 20290197)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_100_p4 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219542903354249561476347985920, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13928800 13928800) (.lf 14622336 15650776)) (.spT (.lf 13915121 13915121) (.lf 14608084 15636524))) (.lf 20263575 20263575)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_100_p5 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25362833 25362833) (.lf 26832212 28752252)) (.spT (.lf 25336871 25336871) (.lf 26806008 28726049))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_100_p6 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219620274606704897743529181184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13901487 13901487) (.lf 14600938 15619641)) (.spT (.lf 13887899 13887899) (.lf 14586707 15605410))) (.lf 20237158 20237158)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_100_p7 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219620274606704897743529181184, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13874355 13874355) (.lf 14579560 15598521)) (.spT (.lf 13860855 13860855) (.lf 14565350 15584311))) (.lf 20210944 20210944)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_100_p8 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25311135 25311135) (.lf 26779869 28701596)) (.spT (.lf 25285620 25285620) (.lf 26766793 28675444))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_100_p9 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219697645859160234010710376448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13847399 13847399) (.lf 14558224 15563779)) (.spT (.lf 13833988 13833988) (.lf 14536940 15549590))) (.lf 20184932 20184932)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_100_p10 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219697645859160234010710376448, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13820620 13820620) (.lf 14522720 15536907)) (.spT (.lf 13807296 13807296) (.lf 14522720 15529823))) (.lf 20159118 20159118)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_100_p11 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25260326 25260326) (.lf 26740666 28640306)) (.spT (.lf 25235251 25235251) (.lf 26714565 28614205))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_100 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14011828 14011828) (.lf 14703436 15738788)) (.spT (.lf 13997875 13997875) (.lf 14689063 15724415))) (.lf 20344063 20344063)) (.spT (.spC (.spT (.lf 13983968 13983968) (.lf 14674746 15709106)) (.spT (.lf 13970108 13970108) (.lf 14660387 15694747))) (.lf 20317026 20317026))) (.spC (.spT (.lf 25415436 25415436) (.lf 26871517 28816101)) (.spT (.lf 25389020 25389020) (.lf 26858389 28789847)))) (.spT (.spC (.spT (.spC (.spT (.lf 13956293 13956293) (.lf 14653271 15686210)) (.spT (.lf 13942523 13942523) (.lf 14638933 15671872))) (.lf 20290197 20290197)) (.spT (.spC (.spT (.lf 13928800 13928800) (.lf 14622336 15650776)) (.spT (.lf 13915121 13915121) (.lf 14608084 15636524))) (.lf 20263575 20263575))) (.spC (.spT (.lf 25362833 25362833) (.lf 26832212 28752252)) (.spT (.lf 25336871 25336871) (.lf 26806008 28726049))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13901487 13901487) (.lf 14600938 15619641)) (.spT (.lf 13887899 13887899) (.lf 14586707 15605410))) (.lf 20237158 20237158)) (.spT (.spC (.spT (.lf 13874355 13874355) (.lf 14579560 15598521)) (.spT (.lf 13860855 13860855) (.lf 14565350 15584311))) (.lf 20210944 20210944))) (.spC (.spT (.lf 25311135 25311135) (.lf 26779869 28701596)) (.spT (.lf 25285620 25285620) (.lf 26766793 28675444)))) (.spT (.spC (.spT (.spC (.spT (.lf 13847399 13847399) (.lf 14558224 15563779)) (.spT (.lf 13833988 13833988) (.lf 14536940 15549590))) (.lf 20184932 20184932)) (.spT (.spC (.spT (.lf 13820620 13820620) (.lf 14522720 15536907)) (.spT (.lf 13807296 13807296) (.lf 14522720 15529823))) (.lf 20159118 20159118))) (.spC (.spT (.lf 25260326 25260326) (.lf 26740666 28640306)) (.spT (.lf 25235251 25235251) (.lf 26714565 28614205)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219465532101794225209166790656, 0, true⟩) (by decide +kernel) c4_B1b_sub_100_p0 c4_B1b_sub_100_p1) c4_B1b_sub_100_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219542903354249561476347985920, 0, true⟩) (by decide +kernel) c4_B1b_sub_100_p3 c4_B1b_sub_100_p4) c4_B1b_sub_100_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219620274606704897743529181184, 0, true⟩) (by decide +kernel) c4_B1b_sub_100_p6 c4_B1b_sub_100_p7) c4_B1b_sub_100_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219697645859160234010710376448, 0, true⟩) (by decide +kernel) c4_B1b_sub_100_p9 c4_B1b_sub_100_p10) c4_B1b_sub_100_p11)))

private theorem c4_B1b_sub_101_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219775017111615570277891571712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13794015 13794015) (.lf 14505949 15504638)) (.spT (.lf 13780778 13780778) (.lf 14491797 15497562))) (.lf 20133502 20133502)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_101_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219775017111615570277891571712, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13767583 13767583) (.lf 14484793 15489647)) (.spT (.lf 13754432 13754432) (.lf 14463596 15468450))) (.lf 20108082 20108082)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_101_p2 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25210391 25210391) (.lf 26694953 28593820)) (.spT (.lf 25185746 25185746) (.lf 26668833 28567700))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_101_p3 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219852388364070906545072766976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13741323 13741323) (.lf 14451766 15452703)) (.spT (.lf 13728256 13728256) (.lf 14437653 15438590))) (.lf 20082856 20082856)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_101_p4 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219852388364070906545072766976, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13715232 13715232) (.lf 14430566 15424705)) (.spT (.lf 13702249 13702249) (.lf 14423519 15410613))) (.lf 20057823 20057823)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_101_p5 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25161314 25161314) (.lf 26642865 28532776)) (.spT (.lf 25137093 25137093) (.lf 26642865 28506707))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_101_p6 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219929759616526242812253962240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13689309 13689309) (.lf 14407263 15399995)) (.spT (.lf 13676410 13676410) (.lf 14400225 15385919))) (.lf 20032980 20032980)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_101_p7 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219929759616526242812253962240, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13663552 13663552) (.lf 14386230 15373433)) (.spT (.lf 13650736 13650736) (.lf 14372181 15359384))) (.lf 20008325 20008325)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_101_p8 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25113080 25113080) (.lf 26616999 28480215)) (.spT (.lf 25089274 25089274) (.lf 26590980 28454197))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_101_p9 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220007130868981579079435157504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13637961 13637961) (.lf 14358132 15340198)) (.spT (.lf 13625227 13625227) (.lf 14351115 15333181))) (.lf 19983858 19983858)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_101_p10 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220007130868981579079435157504, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13612534 13612534) (.lf 14337141 15319454)) (.spT (.lf 13599881 13599881) (.lf 14323126 15305439))) (.lf 19959577 19959577)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_101_p11 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25065674 25065674) (.lf 26565063 28432368)) (.spT (.lf 25042276 25042276) (.lf 26552079 28406400))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_101 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13794015 13794015) (.lf 14505949 15504638)) (.spT (.lf 13780778 13780778) (.lf 14491797 15497562))) (.lf 20133502 20133502)) (.spT (.spC (.spT (.lf 13767583 13767583) (.lf 14484793 15489647)) (.spT (.lf 13754432 13754432) (.lf 14463596 15468450))) (.lf 20108082 20108082))) (.spC (.spT (.lf 25210391 25210391) (.lf 26694953 28593820)) (.spT (.lf 25185746 25185746) (.lf 26668833 28567700)))) (.spT (.spC (.spT (.spC (.spT (.lf 13741323 13741323) (.lf 14451766 15452703)) (.spT (.lf 13728256 13728256) (.lf 14437653 15438590))) (.lf 20082856 20082856)) (.spT (.spC (.spT (.lf 13715232 13715232) (.lf 14430566 15424705)) (.spT (.lf 13702249 13702249) (.lf 14423519 15410613))) (.lf 20057823 20057823))) (.spC (.spT (.lf 25161314 25161314) (.lf 26642865 28532776)) (.spT (.lf 25137093 25137093) (.lf 26642865 28506707))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13689309 13689309) (.lf 14407263 15399995)) (.spT (.lf 13676410 13676410) (.lf 14400225 15385919))) (.lf 20032980 20032980)) (.spT (.spC (.spT (.lf 13663552 13663552) (.lf 14386230 15373433)) (.spT (.lf 13650736 13650736) (.lf 14372181 15359384))) (.lf 20008325 20008325))) (.spC (.spT (.lf 25113080 25113080) (.lf 26616999 28480215)) (.spT (.lf 25089274 25089274) (.lf 26590980 28454197)))) (.spT (.spC (.spT (.spC (.spT (.lf 13637961 13637961) (.lf 14358132 15340198)) (.spT (.lf 13625227 13625227) (.lf 14351115 15333181))) (.lf 19983858 19983858)) (.spT (.spC (.spT (.lf 13612534 13612534) (.lf 14337141 15319454)) (.spT (.lf 13599881 13599881) (.lf 14323126 15305439))) (.lf 19959577 19959577))) (.spC (.spT (.lf 25065674 25065674) (.lf 26565063 28432368)) (.spT (.lf 25042276 25042276) (.lf 26552079 28406400)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219775017111615570277891571712, 0, true⟩) (by decide +kernel) c4_B1b_sub_101_p0 c4_B1b_sub_101_p1) c4_B1b_sub_101_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219852388364070906545072766976, 0, true⟩) (by decide +kernel) c4_B1b_sub_101_p3 c4_B1b_sub_101_p4) c4_B1b_sub_101_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219929759616526242812253962240, 0, true⟩) (by decide +kernel) c4_B1b_sub_101_p6 c4_B1b_sub_101_p7) c4_B1b_sub_101_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220007130868981579079435157504, 0, true⟩) (by decide +kernel) c4_B1b_sub_101_p9 c4_B1b_sub_101_p10) c4_B1b_sub_101_p11)))

private theorem c4_B1b_sub_102_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220084502121436915346616352768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13587269 13587269) (.lf 14313581 15291419)) (.spT (.lf 13574697 13574697) (.lf 14299589 15277428))) (.lf 19935479 19935479)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_102_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220084502121436915346616352768, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13562165 13562165) (.lf 14292627 15262467)) (.spT (.lf 13549672 13549672) (.lf 14271660 15248489))) (.lf 19911564 19911564)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_102_p2 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25019081 25019081) (.lf 26534384 28376495)) (.spT (.lf 24996085 24996085) (.lf 26508472 28350583))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_102_p3 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220161873373892251613797548032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13537220 13537220) (.lf 14264739 15233117)) (.spT (.lf 13524807 13524807) (.lf 14250781 15226138))) (.lf 19887830 19887830)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_102_p4 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220161873373892251613797548032, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13512433 13512433) (.lf 14241265 15204301)) (.spT (.lf 13500098 13500098) (.lf 14234325 15197361))) (.lf 19864275 19864275)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_102_p5 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24973287 24973287) (.lf 26495566 28326445)) (.spT (.lf 24950686 24950686) (.lf 26469704 28300583))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_102_p6 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220239244626347587880978743296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13487802 13487802) (.lf 14220380 15181955)) (.spT (.lf 13475546 13475546) (.lf 14206520 15168095))) (.lf 19840897 19840897)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_102_p7 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220239244626347587880978743296, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13463327 13463327) (.lf 14199569 15158883)) (.spT (.lf 13451148 13451148) (.lf 14192646 15151960))) (.lf 19817695 19817695)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_102_p8 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24928279 24928279) (.lf 26456697 28276364)) (.spT (.lf 24906066 24906066) (.lf 26430886 28250553))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_102_p9 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220316615878802924148159938560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13439006 13439006) (.lf 14171876 15132109)) (.spT (.lf 13426903 13426903) (.lf 14171876 15118283))) (.lf 19794668 19794668)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_102_p10 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220316615878802924148159938560, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13414837 13414837) (.lf 14158010 15104668)) (.spT (.lf 13402810 13402810) (.lf 14151107 15097765))) (.lf 19771815 19771815)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_102_p11 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24884043 24884043) (.lf 26405075 28236940)) (.spT (.lf 24862211 24862211) (.lf 26392194 28211179))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_102 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13587269 13587269) (.lf 14313581 15291419)) (.spT (.lf 13574697 13574697) (.lf 14299589 15277428))) (.lf 19935479 19935479)) (.spT (.spC (.spT (.lf 13562165 13562165) (.lf 14292627 15262467)) (.spT (.lf 13549672 13549672) (.lf 14271660 15248489))) (.lf 19911564 19911564))) (.spC (.spT (.lf 25019081 25019081) (.lf 26534384 28376495)) (.spT (.lf 24996085 24996085) (.lf 26508472 28350583)))) (.spT (.spC (.spT (.spC (.spT (.lf 13537220 13537220) (.lf 14264739 15233117)) (.spT (.lf 13524807 13524807) (.lf 14250781 15226138))) (.lf 19887830 19887830)) (.spT (.spC (.spT (.lf 13512433 13512433) (.lf 14241265 15204301)) (.spT (.lf 13500098 13500098) (.lf 14234325 15197361))) (.lf 19864275 19864275))) (.spC (.spT (.lf 24973287 24973287) (.lf 26495566 28326445)) (.spT (.lf 24950686 24950686) (.lf 26469704 28300583))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13487802 13487802) (.lf 14220380 15181955)) (.spT (.lf 13475546 13475546) (.lf 14206520 15168095))) (.lf 19840897 19840897)) (.spT (.spC (.spT (.lf 13463327 13463327) (.lf 14199569 15158883)) (.spT (.lf 13451148 13451148) (.lf 14192646 15151960))) (.lf 19817695 19817695))) (.spC (.spT (.lf 24928279 24928279) (.lf 26456697 28276364)) (.spT (.lf 24906066 24906066) (.lf 26430886 28250553)))) (.spT (.spC (.spT (.spC (.spT (.lf 13439006 13439006) (.lf 14171876 15132109)) (.spT (.lf 13426903 13426903) (.lf 14171876 15118283))) (.lf 19794668 19794668)) (.spT (.spC (.spT (.lf 13414837 13414837) (.lf 14158010 15104668)) (.spT (.lf 13402810 13402810) (.lf 14151107 15097765))) (.lf 19771815 19771815))) (.spC (.spT (.lf 24884043 24884043) (.lf 26405075 28236940)) (.spT (.lf 24862211 24862211) (.lf 26392194 28211179)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220084502121436915346616352768, 0, true⟩) (by decide +kernel) c4_B1b_sub_102_p0 c4_B1b_sub_102_p1) c4_B1b_sub_102_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220161873373892251613797548032, 0, true⟩) (by decide +kernel) c4_B1b_sub_102_p3 c4_B1b_sub_102_p4) c4_B1b_sub_102_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220239244626347587880978743296, 0, true⟩) (by decide +kernel) c4_B1b_sub_102_p6 c4_B1b_sub_102_p7) c4_B1b_sub_102_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220316615878802924148159938560, 0, true⟩) (by decide +kernel) c4_B1b_sub_102_p9 c4_B1b_sub_102_p10) c4_B1b_sub_102_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14011828 14011828) (.lf 14703436 15738788)) (.spT (.lf 13997875 13997875) (.lf 14689063 15724415))) (.lf 20344063 20344063)) (.spT (.spC (.spT (.lf 13983968 13983968) (.lf 14674746 15709106)) (.spT (.lf 13970108 13970108) (.lf 14660387 15694747))) (.lf 20317026 20317026))) (.spC (.spT (.lf 25415436 25415436) (.lf 26871517 28816101)) (.spT (.lf 25389020 25389020) (.lf 26858389 28789847)))) (.spT (.spC (.spT (.spC (.spT (.lf 13956293 13956293) (.lf 14653271 15686210)) (.spT (.lf 13942523 13942523) (.lf 14638933 15671872))) (.lf 20290197 20290197)) (.spT (.spC (.spT (.lf 13928800 13928800) (.lf 14622336 15650776)) (.spT (.lf 13915121 13915121) (.lf 14608084 15636524))) (.lf 20263575 20263575))) (.spC (.spT (.lf 25362833 25362833) (.lf 26832212 28752252)) (.spT (.lf 25336871 25336871) (.lf 26806008 28726049))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13901487 13901487) (.lf 14600938 15619641)) (.spT (.lf 13887899 13887899) (.lf 14586707 15605410))) (.lf 20237158 20237158)) (.spT (.spC (.spT (.lf 13874355 13874355) (.lf 14579560 15598521)) (.spT (.lf 13860855 13860855) (.lf 14565350 15584311))) (.lf 20210944 20210944))) (.spC (.spT (.lf 25311135 25311135) (.lf 26779869 28701596)) (.spT (.lf 25285620 25285620) (.lf 26766793 28675444)))) (.spT (.spC (.spT (.spC (.spT (.lf 13847399 13847399) (.lf 14558224 15563779)) (.spT (.lf 13833988 13833988) (.lf 14536940 15549590))) (.lf 20184932 20184932)) (.spT (.spC (.spT (.lf 13820620 13820620) (.lf 14522720 15536907)) (.spT (.lf 13807296 13807296) (.lf 14522720 15529823))) (.lf 20159118 20159118))) (.spC (.spT (.lf 25260326 25260326) (.lf 26740666 28640306)) (.spT (.lf 25235251 25235251) (.lf 26714565 28614205)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13794015 13794015) (.lf 14505949 15504638)) (.spT (.lf 13780778 13780778) (.lf 14491797 15497562))) (.lf 20133502 20133502)) (.spT (.spC (.spT (.lf 13767583 13767583) (.lf 14484793 15489647)) (.spT (.lf 13754432 13754432) (.lf 14463596 15468450))) (.lf 20108082 20108082))) (.spC (.spT (.lf 25210391 25210391) (.lf 26694953 28593820)) (.spT (.lf 25185746 25185746) (.lf 26668833 28567700)))) (.spT (.spC (.spT (.spC (.spT (.lf 13741323 13741323) (.lf 14451766 15452703)) (.spT (.lf 13728256 13728256) (.lf 14437653 15438590))) (.lf 20082856 20082856)) (.spT (.spC (.spT (.lf 13715232 13715232) (.lf 14430566 15424705)) (.spT (.lf 13702249 13702249) (.lf 14423519 15410613))) (.lf 20057823 20057823))) (.spC (.spT (.lf 25161314 25161314) (.lf 26642865 28532776)) (.spT (.lf 25137093 25137093) (.lf 26642865 28506707))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13689309 13689309) (.lf 14407263 15399995)) (.spT (.lf 13676410 13676410) (.lf 14400225 15385919))) (.lf 20032980 20032980)) (.spT (.spC (.spT (.lf 13663552 13663552) (.lf 14386230 15373433)) (.spT (.lf 13650736 13650736) (.lf 14372181 15359384))) (.lf 20008325 20008325))) (.spC (.spT (.lf 25113080 25113080) (.lf 26616999 28480215)) (.spT (.lf 25089274 25089274) (.lf 26590980 28454197)))) (.spT (.spC (.spT (.spC (.spT (.lf 13637961 13637961) (.lf 14358132 15340198)) (.spT (.lf 13625227 13625227) (.lf 14351115 15333181))) (.lf 19983858 19983858)) (.spT (.spC (.spT (.lf 13612534 13612534) (.lf 14337141 15319454)) (.spT (.lf 13599881 13599881) (.lf 14323126 15305439))) (.lf 19959577 19959577))) (.spC (.spT (.lf 25065674 25065674) (.lf 26565063 28432368)) (.spT (.lf 25042276 25042276) (.lf 26552079 28406400)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13587269 13587269) (.lf 14313581 15291419)) (.spT (.lf 13574697 13574697) (.lf 14299589 15277428))) (.lf 19935479 19935479)) (.spT (.spC (.spT (.lf 13562165 13562165) (.lf 14292627 15262467)) (.spT (.lf 13549672 13549672) (.lf 14271660 15248489))) (.lf 19911564 19911564))) (.spC (.spT (.lf 25019081 25019081) (.lf 26534384 28376495)) (.spT (.lf 24996085 24996085) (.lf 26508472 28350583)))) (.spT (.spC (.spT (.spC (.spT (.lf 13537220 13537220) (.lf 14264739 15233117)) (.spT (.lf 13524807 13524807) (.lf 14250781 15226138))) (.lf 19887830 19887830)) (.spT (.spC (.spT (.lf 13512433 13512433) (.lf 14241265 15204301)) (.spT (.lf 13500098 13500098) (.lf 14234325 15197361))) (.lf 19864275 19864275))) (.spC (.spT (.lf 24973287 24973287) (.lf 26495566 28326445)) (.spT (.lf 24950686 24950686) (.lf 26469704 28300583))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13487802 13487802) (.lf 14220380 15181955)) (.spT (.lf 13475546 13475546) (.lf 14206520 15168095))) (.lf 19840897 19840897)) (.spT (.spC (.spT (.lf 13463327 13463327) (.lf 14199569 15158883)) (.spT (.lf 13451148 13451148) (.lf 14192646 15151960))) (.lf 19817695 19817695))) (.spC (.spT (.lf 24928279 24928279) (.lf 26456697 28276364)) (.spT (.lf 24906066 24906066) (.lf 26430886 28250553)))) (.spT (.spC (.spT (.spC (.spT (.lf 13439006 13439006) (.lf 14171876 15132109)) (.spT (.lf 13426903 13426903) (.lf 14171876 15118283))) (.lf 19794668 19794668)) (.spT (.spC (.spT (.lf 13414837 13414837) (.lf 14158010 15104668)) (.spT (.lf 13402810 13402810) (.lf 14151107 15097765))) (.lf 19771815 19771815))) (.spC (.spT (.lf 24884043 24884043) (.lf 26405075 28236940)) (.spT (.lf 24862211 24862211) (.lf 26392194 28211179)))))) = true) :=
  ⟨c4_B1b_sub_100, c4_B1b_sub_101, c4_B1b_sub_102⟩
