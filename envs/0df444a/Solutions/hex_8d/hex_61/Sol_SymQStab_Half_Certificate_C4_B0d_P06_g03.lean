-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P06_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:35:20.937937+00:00
-- url     : https://prove2.me/submissions/44fc4512-7b9b-4c74-832b-bc77ee23e127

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_114_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219465532101794225209166790656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13805922 13805922) (.lf 14779928 15305003)) (.spT (.lf 13792174 13792174) (.lf 14765480 15290555))) (.lf 20045104 20045104)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_114_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219465532101794225209166790656, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13778472 13778472) (.lf 14751000 15277427)) (.spT (.lf 13764815 13764815) (.lf 14729361 15263000))) (.lf 20018464 20018464)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_114_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25041953 25041953) (.lf 27013647 28027797)) (.spT (.lf 25015925 25015925) (.lf 26987343 27988342))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_114_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219542903354249561476347985920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13751203 13751203) (.lf 14725225 15248210)) (.spT (.lf 13737636 13737636) (.lf 14710887 15233872))) (.lf 19992029 19992029)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_114_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219542903354249561476347985920, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13724114 13724114) (.lf 14696535 15218403)) (.spT (.lf 13710636 13710636) (.lf 14682211 15204079))) (.lf 19965799 19965799)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_114_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24990122 24990122) (.lf 26960963 27974711)) (.spT (.lf 24964542 24964542) (.lf 26934711 27922206))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_114_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219620274606704897743529181184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13697203 13697203) (.lf 14675000 15196344)) (.spT (.lf 13683814 13683814) (.lf 14660703 15182048))) (.lf 19939770 19939770)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_114_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219620274606704897743529181184, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13670469 13670469) (.lf 14646376 15167860)) (.spT (.lf 13657168 13657168) (.lf 14632101 15153585))) (.lf 19913941 19913941)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_114_p8 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24939184 24939184) (.lf 26915733 27910943)) (.spT (.lf 24914044 24914044) (.lf 26889461 27884671))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_114_p9 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219697645859160234010710376448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13643910 13643910) (.lf 14617815 15138582)) (.spT (.lf 13630695 13630695) (.lf 14610688 15124328))) (.lf 19888311 19888311)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_114_p10 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219697645859160234010710376448, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13617524 13617524) (.lf 14596427 15114814)) (.spT (.lf 13604396 13604396) (.lf 14589303 15100566))) (.lf 19862877 19862877)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_114_p11 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24889122 24889122) (.lf 26876325 27858038)) (.spT (.lf 24864415 24864415) (.lf 26850104 27831817))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_114 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13805922 13805922) (.lf 14779928 15305003)) (.spT (.lf 13792174 13792174) (.lf 14765480 15290555))) (.lf 20045104 20045104)) (.spT (.spC (.spT (.lf 13778472 13778472) (.lf 14751000 15277427)) (.spT (.lf 13764815 13764815) (.lf 14729361 15263000))) (.lf 20018464 20018464))) (.spC (.spT (.lf 25041953 25041953) (.lf 27013647 28027797)) (.spT (.lf 25015925 25015925) (.lf 26987343 27988342)))) (.spT (.spC (.spT (.spC (.spT (.lf 13751203 13751203) (.lf 14725225 15248210)) (.spT (.lf 13737636 13737636) (.lf 14710887 15233872))) (.lf 19992029 19992029)) (.spT (.spC (.spT (.lf 13724114 13724114) (.lf 14696535 15218403)) (.spT (.lf 13710636 13710636) (.lf 14682211 15204079))) (.lf 19965799 19965799))) (.spC (.spT (.lf 24990122 24990122) (.lf 26960963 27974711)) (.spT (.lf 24964542 24964542) (.lf 26934711 27922206))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13697203 13697203) (.lf 14675000 15196344)) (.spT (.lf 13683814 13683814) (.lf 14660703 15182048))) (.lf 19939770 19939770)) (.spT (.spC (.spT (.lf 13670469 13670469) (.lf 14646376 15167860)) (.spT (.lf 13657168 13657168) (.lf 14632101 15153585))) (.lf 19913941 19913941))) (.spC (.spT (.lf 24939184 24939184) (.lf 26915733 27910943)) (.spT (.lf 24914044 24914044) (.lf 26889461 27884671)))) (.spT (.spC (.spT (.spC (.spT (.lf 13643910 13643910) (.lf 14617815 15138582)) (.spT (.lf 13630695 13630695) (.lf 14610688 15124328))) (.lf 19888311 19888311)) (.spT (.spC (.spT (.lf 13617524 13617524) (.lf 14596427 15114814)) (.spT (.lf 13604396 13604396) (.lf 14589303 15100566))) (.lf 19862877 19862877))) (.spC (.spT (.lf 24889122 24889122) (.lf 26876325 27858038)) (.spT (.lf 24864415 24864415) (.lf 26850104 27831817)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219465532101794225209166790656, 0, true⟩) (by decide +kernel) c4_B0d_sub_114_p0 c4_B0d_sub_114_p1) c4_B0d_sub_114_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219542903354249561476347985920, 0, true⟩) (by decide +kernel) c4_B0d_sub_114_p3 c4_B0d_sub_114_p4) c4_B0d_sub_114_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219620274606704897743529181184, 0, true⟩) (by decide +kernel) c4_B0d_sub_114_p6 c4_B0d_sub_114_p7) c4_B0d_sub_114_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219697645859160234010710376448, 0, true⟩) (by decide +kernel) c4_B0d_sub_114_p9 c4_B0d_sub_114_p10) c4_B0d_sub_114_p11)))

private theorem c4_B0d_sub_115_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219775017111615570277891571712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13591310 13591310) (.lf 14567858 15085865)) (.spT (.lf 13578267 13578267) (.lf 14560748 15071646))) (.lf 19837637 19837637)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_115_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219775017111615570277891571712, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13565267 13565267) (.lf 14546508 15057534)) (.spT (.lf 13552308 13552308) (.lf 14532309 15043336))) (.lf 19812591 19812591)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_115_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24839921 24839921) (.lf 26810618 27794413)) (.spT (.lf 24815638 24815638) (.lf 26797540 27781334))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_115_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219852388364070906545072766976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13539392 13539392) (.lf 14517948 15027225)) (.spT (.lf 13526517 13526517) (.lf 14503700 15027225))) (.lf 19787736 19787736)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_115_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219852388364070906545072766976, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13513684 13513684) (.lf 14489703 14999155)) (.spT (.lf 13500893 13500893) (.lf 14489703 14999155))) (.lf 19763070 19763070)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_115_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24791565 24791565) (.lf 26765202 27748694)) (.spT (.lf 24767699 24767699) (.lf 26765202 27722505))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_115_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219929759616526242812253962240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13488142 13488142) (.lf 14468502 14970125)) (.spT (.lf 13475433 13475433) (.lf 14454303 14955926))) (.lf 19738592 19738592)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_115_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219929759616526242812253962240, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13462765 13462765) (.lf 14447369 14955085)) (.spT (.lf 13450137 13450137) (.lf 14433191 14926729))) (.lf 19714300 19714300)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_115_p8 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24744039 24744039) (.lf 26739204 27711525)) (.spT (.lf 24720583 24720583) (.lf 26713079 27685400))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_115_p9 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220007130868981579079435157504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13437550 13437550) (.lf 14440367 14934405)) (.spT (.lf 13425003 13425003) (.lf 14412053 14906091))) (.lf 19690193 19690193)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_115_p10 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220007130868981579079435157504, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13412496 13412496) (.lf 14402956 14902824)) (.spT (.lf 13400029 13400029) (.lf 14388877 14888745))) (.lf 19666268 19666268)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_115_p11 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24697330 24697330) (.lf 26687030 27658968)) (.spT (.lf 24674276 24674276) (.lf 26673993 27632894))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_115 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13591310 13591310) (.lf 14567858 15085865)) (.spT (.lf 13578267 13578267) (.lf 14560748 15071646))) (.lf 19837637 19837637)) (.spT (.spC (.spT (.lf 13565267 13565267) (.lf 14546508 15057534)) (.spT (.lf 13552308 13552308) (.lf 14532309 15043336))) (.lf 19812591 19812591))) (.spC (.spT (.lf 24839921 24839921) (.lf 26810618 27794413)) (.spT (.lf 24815638 24815638) (.lf 26797540 27781334)))) (.spT (.spC (.spT (.spC (.spT (.lf 13539392 13539392) (.lf 14517948 15027225)) (.spT (.lf 13526517 13526517) (.lf 14503700 15027225))) (.lf 19787736 19787736)) (.spT (.spC (.spT (.lf 13513684 13513684) (.lf 14489703 14999155)) (.spT (.lf 13500893 13500893) (.lf 14489703 14999155))) (.lf 19763070 19763070))) (.spC (.spT (.lf 24791565 24791565) (.lf 26765202 27748694)) (.spT (.lf 24767699 24767699) (.lf 26765202 27722505))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13488142 13488142) (.lf 14468502 14970125)) (.spT (.lf 13475433 13475433) (.lf 14454303 14955926))) (.lf 19738592 19738592)) (.spT (.spC (.spT (.lf 13462765 13462765) (.lf 14447369 14955085)) (.spT (.lf 13450137 13450137) (.lf 14433191 14926729))) (.lf 19714300 19714300))) (.spC (.spT (.lf 24744039 24744039) (.lf 26739204 27711525)) (.spT (.lf 24720583 24720583) (.lf 26713079 27685400)))) (.spT (.spC (.spT (.spC (.spT (.lf 13437550 13437550) (.lf 14440367 14934405)) (.spT (.lf 13425003 13425003) (.lf 14412053 14906091))) (.lf 19690193 19690193)) (.spT (.spC (.spT (.lf 13412496 13412496) (.lf 14402956 14902824)) (.spT (.lf 13400029 13400029) (.lf 14388877 14888745))) (.lf 19666268 19666268))) (.spC (.spT (.lf 24697330 24697330) (.lf 26687030 27658968)) (.spT (.lf 24674276 24674276) (.lf 26673993 27632894)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219775017111615570277891571712, 0, true⟩) (by decide +kernel) c4_B0d_sub_115_p0 c4_B0d_sub_115_p1) c4_B0d_sub_115_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219852388364070906545072766976, 0, true⟩) (by decide +kernel) c4_B0d_sub_115_p3 c4_B0d_sub_115_p4) c4_B0d_sub_115_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219929759616526242812253962240, 0, true⟩) (by decide +kernel) c4_B0d_sub_115_p6 c4_B0d_sub_115_p7) c4_B0d_sub_115_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220007130868981579079435157504, 0, true⟩) (by decide +kernel) c4_B0d_sub_115_p9 c4_B0d_sub_115_p10) c4_B0d_sub_115_p11)))

private theorem c4_B0d_sub_116_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220084502121436915346616352768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13387602 13387602) (.lf 14381448 14873989)) (.spT (.lf 13375215 13375215) (.lf 14367390 14866960))) (.lf 19642525 19642525)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_116_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220084502121436915346616352768, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13362867 13362867) (.lf 14350733 14846012)) (.spT (.lf 13350558 13350558) (.lf 14343746 14839025))) (.lf 19618961 19618961)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_116_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24651421 24651421) (.lf 26647197 27609741)) (.spT (.lf 24628764 24628764) (.lf 26621174 27583719))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_116_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220161873373892251613797548032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13338288 13338288) (.lf 14336719 14824247)) (.spT (.lf 13326058 13326058) (.lf 14315779 14810288))) (.lf 19595575 19595575)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_116_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220161873373892251613797548032, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13313866 13313866) (.lf 14301799 14803404)) (.spT (.lf 13301712 13301712) (.lf 14294829 14789464))) (.lf 19572366 19572366)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_116_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24606301 24606301) (.lf 26595202 27557365)) (.spT (.lf 24584032 24584032) (.lf 26582217 27531393))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_116_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220239244626347587880978743296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13289597 13289597) (.lf 14280866 14775969)) (.spT (.lf 13277520 13277520) (.lf 14266947 14762050))) (.lf 19549332 19549332)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_116_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220239244626347587880978743296, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13265482 13265482) (.lf 14266865 14755191)) (.spT (.lf 13253481 13253481) (.lf 14246028 14734354))) (.lf 19526471 19526471)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_116_p8 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24561954 24561954) (.lf 26569230 27505070)) (.spT (.lf 24540067 24540067) (.lf 26543309 27492109))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_116_p9 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220316615878802924148159938560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13241518 13241518) (.lf 14239082 14725461)) (.spT (.lf 13229592 13229592) (.lf 14225204 14711582))) (.lf 19503783 19503783)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_116_p10 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220316615878802924148159938560, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13217704 13217704) (.lf 14211298 14696544)) (.spT (.lf 13205853 13205853) (.lf 14204366 14689611))) (.lf 19481265 19481265)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_116_p11 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24518369 24518369) (.lf 26517388 27468212)) (.spT (.lf 24496857 24496857) (.lf 26504453 27442341))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_116 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13387602 13387602) (.lf 14381448 14873989)) (.spT (.lf 13375215 13375215) (.lf 14367390 14866960))) (.lf 19642525 19642525)) (.spT (.spC (.spT (.lf 13362867 13362867) (.lf 14350733 14846012)) (.spT (.lf 13350558 13350558) (.lf 14343746 14839025))) (.lf 19618961 19618961))) (.spC (.spT (.lf 24651421 24651421) (.lf 26647197 27609741)) (.spT (.lf 24628764 24628764) (.lf 26621174 27583719)))) (.spT (.spC (.spT (.spC (.spT (.lf 13338288 13338288) (.lf 14336719 14824247)) (.spT (.lf 13326058 13326058) (.lf 14315779 14810288))) (.lf 19595575 19595575)) (.spT (.spC (.spT (.lf 13313866 13313866) (.lf 14301799 14803404)) (.spT (.lf 13301712 13301712) (.lf 14294829 14789464))) (.lf 19572366 19572366))) (.spC (.spT (.lf 24606301 24606301) (.lf 26595202 27557365)) (.spT (.lf 24584032 24584032) (.lf 26582217 27531393))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13289597 13289597) (.lf 14280866 14775969)) (.spT (.lf 13277520 13277520) (.lf 14266947 14762050))) (.lf 19549332 19549332)) (.spT (.spC (.spT (.lf 13265482 13265482) (.lf 14266865 14755191)) (.spT (.lf 13253481 13253481) (.lf 14246028 14734354))) (.lf 19526471 19526471))) (.spC (.spT (.lf 24561954 24561954) (.lf 26569230 27505070)) (.spT (.lf 24540067 24540067) (.lf 26543309 27492109)))) (.spT (.spC (.spT (.spC (.spT (.lf 13241518 13241518) (.lf 14239082 14725461)) (.spT (.lf 13229592 13229592) (.lf 14225204 14711582))) (.lf 19503783 19503783)) (.spT (.spC (.spT (.lf 13217704 13217704) (.lf 14211298 14696544)) (.spT (.lf 13205853 13205853) (.lf 14204366 14689611))) (.lf 19481265 19481265))) (.spC (.spT (.lf 24518369 24518369) (.lf 26517388 27468212)) (.spT (.lf 24496857 24496857) (.lf 26504453 27442341)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220084502121436915346616352768, 0, true⟩) (by decide +kernel) c4_B0d_sub_116_p0 c4_B0d_sub_116_p1) c4_B0d_sub_116_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220161873373892251613797548032, 0, true⟩) (by decide +kernel) c4_B0d_sub_116_p3 c4_B0d_sub_116_p4) c4_B0d_sub_116_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220239244626347587880978743296, 0, true⟩) (by decide +kernel) c4_B0d_sub_116_p6 c4_B0d_sub_116_p7) c4_B0d_sub_116_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220316615878802924148159938560, 0, true⟩) (by decide +kernel) c4_B0d_sub_116_p9 c4_B0d_sub_116_p10) c4_B0d_sub_116_p11)))

private theorem c4_B0d_sub_117_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220393987131258260415341133824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13194040 13194040) (.lf 14197433 14676152)) (.spT (.lf 13182263 13182263) (.lf 14183582 14662300))) (.lf 19458916 19458916)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_117_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220393987131258260415341133824, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13170523 13170523) (.lf 14169677 14648577)) (.spT (.lf 13158819 13158819) (.lf 14162765 14641664))) (.lf 19436734 19436734)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_117_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24475531 24475531) (.lf 26478531 27428928)) (.spT (.lf 24454389 24454389) (.lf 26465621 27390198))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_117_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220471358383713596682522329088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13147152 13147152) (.lf 14148974 14624715)) (.spT (.lf 13135522 13135522) (.lf 14135164 14617810))) (.lf 19414719 19414719)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_117_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220471358383713596682522329088, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13123927 13123927) (.lf 14128208 14605304)) (.spT (.lf 13112369 13112369) (.lf 14114417 14591513))) (.lf 19392869 19392869)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_117_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24433429 24433429) (.lf 26439750 27379254)) (.spT (.lf 24412649 24412649) (.lf 26426865 27353484))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_117_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220548729636168932949703524352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13100846 13100846) (.lf 14107539 14581387)) (.spT (.lf 13089359 13089359) (.lf 14093762 14574499))) (.lf 19371182 19371182)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_117_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220548729636168932949703524352, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13077907 13077907) (.lf 14079904 14555158)) (.spT (.lf 13066491 13066491) (.lf 14066155 14541408))) (.lf 19349657 19349657)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_117_p8 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24392049 24392049) (.lf 26413892 27336481)) (.spT (.lf 24371627 24371627) (.lf 26388160 27310749))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_117_p9 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220626100888624269216884719616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13055110 13055110) (.lf 14058933 14534682)) (.spT (.lf 13043764 13043764) (.lf 14045230 14520980))) (.lf 19328293 19328293)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_117_p10 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220626100888624269216884719616, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13032453 13032453) (.lf 14038372 14513000)) (.spT (.lf 13021177 13021177) (.lf 14031528 14499310))) (.lf 19307088 19307088)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_117_p11 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24351381 24351381) (.lf 26375194 27284576)) (.spT (.lf 24331310 24331310) (.lf 26349512 27271735))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_117 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13194040 13194040) (.lf 14197433 14676152)) (.spT (.lf 13182263 13182263) (.lf 14183582 14662300))) (.lf 19458916 19458916)) (.spT (.spC (.spT (.lf 13170523 13170523) (.lf 14169677 14648577)) (.spT (.lf 13158819 13158819) (.lf 14162765 14641664))) (.lf 19436734 19436734))) (.spC (.spT (.lf 24475531 24475531) (.lf 26478531 27428928)) (.spT (.lf 24454389 24454389) (.lf 26465621 27390198)))) (.spT (.spC (.spT (.spC (.spT (.lf 13147152 13147152) (.lf 14148974 14624715)) (.spT (.lf 13135522 13135522) (.lf 14135164 14617810))) (.lf 19414719 19414719)) (.spT (.spC (.spT (.lf 13123927 13123927) (.lf 14128208 14605304)) (.spT (.lf 13112369 13112369) (.lf 14114417 14591513))) (.lf 19392869 19392869))) (.spC (.spT (.lf 24433429 24433429) (.lf 26439750 27379254)) (.spT (.lf 24412649 24412649) (.lf 26426865 27353484))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13100846 13100846) (.lf 14107539 14581387)) (.spT (.lf 13089359 13089359) (.lf 14093762 14574499))) (.lf 19371182 19371182)) (.spT (.spC (.spT (.lf 13077907 13077907) (.lf 14079904 14555158)) (.spT (.lf 13066491 13066491) (.lf 14066155 14541408))) (.lf 19349657 19349657))) (.spC (.spT (.lf 24392049 24392049) (.lf 26413892 27336481)) (.spT (.lf 24371627 24371627) (.lf 26388160 27310749)))) (.spT (.spC (.spT (.spC (.spT (.lf 13055110 13055110) (.lf 14058933 14534682)) (.spT (.lf 13043764 13043764) (.lf 14045230 14520980))) (.lf 19328293 19328293)) (.spT (.spC (.spT (.lf 13032453 13032453) (.lf 14038372 14513000)) (.spT (.lf 13021177 13021177) (.lf 14031528 14499310))) (.lf 19307088 19307088))) (.spC (.spT (.lf 24351381 24351381) (.lf 26375194 27284576)) (.spT (.lf 24331310 24331310) (.lf 26349512 27271735)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220393987131258260415341133824, 0, true⟩) (by decide +kernel) c4_B0d_sub_117_p0 c4_B0d_sub_117_p1) c4_B0d_sub_117_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220471358383713596682522329088, 0, true⟩) (by decide +kernel) c4_B0d_sub_117_p3 c4_B0d_sub_117_p4) c4_B0d_sub_117_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220548729636168932949703524352, 0, true⟩) (by decide +kernel) c4_B0d_sub_117_p6 c4_B0d_sub_117_p7) c4_B0d_sub_117_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220626100888624269216884719616, 0, true⟩) (by decide +kernel) c4_B0d_sub_117_p9 c4_B0d_sub_117_p10) c4_B0d_sub_117_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13805922 13805922) (.lf 14779928 15305003)) (.spT (.lf 13792174 13792174) (.lf 14765480 15290555))) (.lf 20045104 20045104)) (.spT (.spC (.spT (.lf 13778472 13778472) (.lf 14751000 15277427)) (.spT (.lf 13764815 13764815) (.lf 14729361 15263000))) (.lf 20018464 20018464))) (.spC (.spT (.lf 25041953 25041953) (.lf 27013647 28027797)) (.spT (.lf 25015925 25015925) (.lf 26987343 27988342)))) (.spT (.spC (.spT (.spC (.spT (.lf 13751203 13751203) (.lf 14725225 15248210)) (.spT (.lf 13737636 13737636) (.lf 14710887 15233872))) (.lf 19992029 19992029)) (.spT (.spC (.spT (.lf 13724114 13724114) (.lf 14696535 15218403)) (.spT (.lf 13710636 13710636) (.lf 14682211 15204079))) (.lf 19965799 19965799))) (.spC (.spT (.lf 24990122 24990122) (.lf 26960963 27974711)) (.spT (.lf 24964542 24964542) (.lf 26934711 27922206))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13697203 13697203) (.lf 14675000 15196344)) (.spT (.lf 13683814 13683814) (.lf 14660703 15182048))) (.lf 19939770 19939770)) (.spT (.spC (.spT (.lf 13670469 13670469) (.lf 14646376 15167860)) (.spT (.lf 13657168 13657168) (.lf 14632101 15153585))) (.lf 19913941 19913941))) (.spC (.spT (.lf 24939184 24939184) (.lf 26915733 27910943)) (.spT (.lf 24914044 24914044) (.lf 26889461 27884671)))) (.spT (.spC (.spT (.spC (.spT (.lf 13643910 13643910) (.lf 14617815 15138582)) (.spT (.lf 13630695 13630695) (.lf 14610688 15124328))) (.lf 19888311 19888311)) (.spT (.spC (.spT (.lf 13617524 13617524) (.lf 14596427 15114814)) (.spT (.lf 13604396 13604396) (.lf 14589303 15100566))) (.lf 19862877 19862877))) (.spC (.spT (.lf 24889122 24889122) (.lf 26876325 27858038)) (.spT (.lf 24864415 24864415) (.lf 26850104 27831817)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13591310 13591310) (.lf 14567858 15085865)) (.spT (.lf 13578267 13578267) (.lf 14560748 15071646))) (.lf 19837637 19837637)) (.spT (.spC (.spT (.lf 13565267 13565267) (.lf 14546508 15057534)) (.spT (.lf 13552308 13552308) (.lf 14532309 15043336))) (.lf 19812591 19812591))) (.spC (.spT (.lf 24839921 24839921) (.lf 26810618 27794413)) (.spT (.lf 24815638 24815638) (.lf 26797540 27781334)))) (.spT (.spC (.spT (.spC (.spT (.lf 13539392 13539392) (.lf 14517948 15027225)) (.spT (.lf 13526517 13526517) (.lf 14503700 15027225))) (.lf 19787736 19787736)) (.spT (.spC (.spT (.lf 13513684 13513684) (.lf 14489703 14999155)) (.spT (.lf 13500893 13500893) (.lf 14489703 14999155))) (.lf 19763070 19763070))) (.spC (.spT (.lf 24791565 24791565) (.lf 26765202 27748694)) (.spT (.lf 24767699 24767699) (.lf 26765202 27722505))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13488142 13488142) (.lf 14468502 14970125)) (.spT (.lf 13475433 13475433) (.lf 14454303 14955926))) (.lf 19738592 19738592)) (.spT (.spC (.spT (.lf 13462765 13462765) (.lf 14447369 14955085)) (.spT (.lf 13450137 13450137) (.lf 14433191 14926729))) (.lf 19714300 19714300))) (.spC (.spT (.lf 24744039 24744039) (.lf 26739204 27711525)) (.spT (.lf 24720583 24720583) (.lf 26713079 27685400)))) (.spT (.spC (.spT (.spC (.spT (.lf 13437550 13437550) (.lf 14440367 14934405)) (.spT (.lf 13425003 13425003) (.lf 14412053 14906091))) (.lf 19690193 19690193)) (.spT (.spC (.spT (.lf 13412496 13412496) (.lf 14402956 14902824)) (.spT (.lf 13400029 13400029) (.lf 14388877 14888745))) (.lf 19666268 19666268))) (.spC (.spT (.lf 24697330 24697330) (.lf 26687030 27658968)) (.spT (.lf 24674276 24674276) (.lf 26673993 27632894)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13387602 13387602) (.lf 14381448 14873989)) (.spT (.lf 13375215 13375215) (.lf 14367390 14866960))) (.lf 19642525 19642525)) (.spT (.spC (.spT (.lf 13362867 13362867) (.lf 14350733 14846012)) (.spT (.lf 13350558 13350558) (.lf 14343746 14839025))) (.lf 19618961 19618961))) (.spC (.spT (.lf 24651421 24651421) (.lf 26647197 27609741)) (.spT (.lf 24628764 24628764) (.lf 26621174 27583719)))) (.spT (.spC (.spT (.spC (.spT (.lf 13338288 13338288) (.lf 14336719 14824247)) (.spT (.lf 13326058 13326058) (.lf 14315779 14810288))) (.lf 19595575 19595575)) (.spT (.spC (.spT (.lf 13313866 13313866) (.lf 14301799 14803404)) (.spT (.lf 13301712 13301712) (.lf 14294829 14789464))) (.lf 19572366 19572366))) (.spC (.spT (.lf 24606301 24606301) (.lf 26595202 27557365)) (.spT (.lf 24584032 24584032) (.lf 26582217 27531393))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13289597 13289597) (.lf 14280866 14775969)) (.spT (.lf 13277520 13277520) (.lf 14266947 14762050))) (.lf 19549332 19549332)) (.spT (.spC (.spT (.lf 13265482 13265482) (.lf 14266865 14755191)) (.spT (.lf 13253481 13253481) (.lf 14246028 14734354))) (.lf 19526471 19526471))) (.spC (.spT (.lf 24561954 24561954) (.lf 26569230 27505070)) (.spT (.lf 24540067 24540067) (.lf 26543309 27492109)))) (.spT (.spC (.spT (.spC (.spT (.lf 13241518 13241518) (.lf 14239082 14725461)) (.spT (.lf 13229592 13229592) (.lf 14225204 14711582))) (.lf 19503783 19503783)) (.spT (.spC (.spT (.lf 13217704 13217704) (.lf 14211298 14696544)) (.spT (.lf 13205853 13205853) (.lf 14204366 14689611))) (.lf 19481265 19481265))) (.spC (.spT (.lf 24518369 24518369) (.lf 26517388 27468212)) (.spT (.lf 24496857 24496857) (.lf 26504453 27442341)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13194040 13194040) (.lf 14197433 14676152)) (.spT (.lf 13182263 13182263) (.lf 14183582 14662300))) (.lf 19458916 19458916)) (.spT (.spC (.spT (.lf 13170523 13170523) (.lf 14169677 14648577)) (.spT (.lf 13158819 13158819) (.lf 14162765 14641664))) (.lf 19436734 19436734))) (.spC (.spT (.lf 24475531 24475531) (.lf 26478531 27428928)) (.spT (.lf 24454389 24454389) (.lf 26465621 27390198)))) (.spT (.spC (.spT (.spC (.spT (.lf 13147152 13147152) (.lf 14148974 14624715)) (.spT (.lf 13135522 13135522) (.lf 14135164 14617810))) (.lf 19414719 19414719)) (.spT (.spC (.spT (.lf 13123927 13123927) (.lf 14128208 14605304)) (.spT (.lf 13112369 13112369) (.lf 14114417 14591513))) (.lf 19392869 19392869))) (.spC (.spT (.lf 24433429 24433429) (.lf 26439750 27379254)) (.spT (.lf 24412649 24412649) (.lf 26426865 27353484))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13100846 13100846) (.lf 14107539 14581387)) (.spT (.lf 13089359 13089359) (.lf 14093762 14574499))) (.lf 19371182 19371182)) (.spT (.spC (.spT (.lf 13077907 13077907) (.lf 14079904 14555158)) (.spT (.lf 13066491 13066491) (.lf 14066155 14541408))) (.lf 19349657 19349657))) (.spC (.spT (.lf 24392049 24392049) (.lf 26413892 27336481)) (.spT (.lf 24371627 24371627) (.lf 26388160 27310749)))) (.spT (.spC (.spT (.spC (.spT (.lf 13055110 13055110) (.lf 14058933 14534682)) (.spT (.lf 13043764 13043764) (.lf 14045230 14520980))) (.lf 19328293 19328293)) (.spT (.spC (.spT (.lf 13032453 13032453) (.lf 14038372 14513000)) (.spT (.lf 13021177 13021177) (.lf 14031528 14499310))) (.lf 19307088 19307088))) (.spC (.spT (.lf 24351381 24351381) (.lf 26375194 27284576)) (.spT (.lf 24331310 24331310) (.lf 26349512 27271735)))))) = true) :=
  ⟨c4_B0d_sub_114, c4_B0d_sub_115, c4_B0d_sub_116, c4_B0d_sub_117⟩
