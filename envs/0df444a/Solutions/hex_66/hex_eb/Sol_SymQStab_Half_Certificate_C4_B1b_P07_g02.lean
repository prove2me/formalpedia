-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P07_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:41:23.076704+00:00
-- url     : https://prove2.me/submissions/8c1d6771-31c8-4502-b354-b82c85e308aa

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

private theorem c4_B1b_sub_137_p0 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230645678081590315816849506304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14766769 14766769) (.lf 15838603 16421118)) (.spT (.lf 14757075 14757075) (.lf 15830873 16413388))) (.lf 21921146 21921146)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_137_p1 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230645678081590315816849506304, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14747427 14747427) (.lf 15825306 16405708)) (.spT (.lf 14737823 14737823) (.lf 15817597 16390291))) (.lf 21910476 21910476)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_137_p2 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27648530 27648530) (.lf 29815652 30933276)) (.spT (.lf 27644761 27644761) (.lf 29815652 30933276))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_137_p3 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230800420586500988351211896832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14728265 14728265) (.lf 15807672 16386899)) (.spT (.lf 14718751 14718751) (.lf 15799957 16371469))) (.lf 21900017 21900017)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_137_p4 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230800420586500988351211896832, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14709282 14709282) (.lf 15792242 16368703)) (.spT (.lf 14699857 14699857) (.lf 15784527 16353273))) (.lf 21889768 21889768)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_137_p5 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27641229 27641229) (.lf 29823177 30940601)) (.spT (.lf 27637932 27637932) (.lf 29823177 30940601))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_137_p6 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423230955163091411660885574287360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14690477 14690477) (.lf 15773529 16344799)) (.spT (.lf 14681140 14681140) (.lf 15773529 16344799))) (.lf 21879728 21879728)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_137_p7 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230955163091411660885574287360, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14671847 14671847) (.lf 15752681 16324058)) (.spT (.lf 14662599 14662599) (.lf 15752681 16316373))) (.lf 21869894 21869894)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_137_p8 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27634867 27634867) (.lf 29830310 30935892)) (.spT (.lf 27632034 27632034) (.lf 29815723 30921305))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_137_p9 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231109905596322333419936677888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14653393 14653393) (.lf 15746689 16304327)) (.spT (.lf 14644231 14644231) (.lf 15739007 16296646))) (.lf 21860265 21860265)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_137_p10 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231109905596322333419936677888, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14635112 14635112) (.lf 15731315 16289007)) (.spT (.lf 14626036 14626036) (.lf 15723637 16281329))) (.lf 21850840 21850840)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_137_p11 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27629431 27629431) (.lf 29826802 30924098)) (.spT (.lf 27627057 27627057) (.lf 29841366 30924098))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_137 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14766769 14766769) (.lf 15838603 16421118)) (.spT (.lf 14757075 14757075) (.lf 15830873 16413388))) (.lf 21921146 21921146)) (.spT (.spC (.spT (.lf 14747427 14747427) (.lf 15825306 16405708)) (.spT (.lf 14737823 14737823) (.lf 15817597 16390291))) (.lf 21910476 21910476))) (.spC (.spT (.lf 27648530 27648530) (.lf 29815652 30933276)) (.spT (.lf 27644761 27644761) (.lf 29815652 30933276)))) (.spT (.spC (.spT (.spC (.spT (.lf 14728265 14728265) (.lf 15807672 16386899)) (.spT (.lf 14718751 14718751) (.lf 15799957 16371469))) (.lf 21900017 21900017)) (.spT (.spC (.spT (.lf 14709282 14709282) (.lf 15792242 16368703)) (.spT (.lf 14699857 14699857) (.lf 15784527 16353273))) (.lf 21889768 21889768))) (.spC (.spT (.lf 27641229 27641229) (.lf 29823177 30940601)) (.spT (.lf 27637932 27637932) (.lf 29823177 30940601))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14690477 14690477) (.lf 15773529 16344799)) (.spT (.lf 14681140 14681140) (.lf 15773529 16344799))) (.lf 21879728 21879728)) (.spT (.spC (.spT (.lf 14671847 14671847) (.lf 15752681 16324058)) (.spT (.lf 14662599 14662599) (.lf 15752681 16316373))) (.lf 21869894 21869894))) (.spC (.spT (.lf 27634867 27634867) (.lf 29830310 30935892)) (.spT (.lf 27632034 27632034) (.lf 29815723 30921305)))) (.spT (.spC (.spT (.spC (.spT (.lf 14653393 14653393) (.lf 15746689 16304327)) (.spT (.lf 14644231 14644231) (.lf 15739007 16296646))) (.lf 21860265 21860265)) (.spT (.spC (.spT (.lf 14635112 14635112) (.lf 15731315 16289007)) (.spT (.lf 14626036 14626036) (.lf 15723637 16281329))) (.lf 21850840 21850840))) (.spC (.spT (.lf 27629431 27629431) (.lf 29826802 30924098)) (.spT (.lf 27627057 27627057) (.lf 29841366 30924098)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230645678081590315816849506304, 0, true⟩) (by decide +kernel) c4_B1b_sub_137_p0 c4_B1b_sub_137_p1) c4_B1b_sub_137_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230800420586500988351211896832, 0, true⟩) (by decide +kernel) c4_B1b_sub_137_p3 c4_B1b_sub_137_p4) c4_B1b_sub_137_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230955163091411660885574287360, 0, true⟩) (by decide +kernel) c4_B1b_sub_137_p6 c4_B1b_sub_137_p7) c4_B1b_sub_137_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231109905596322333419936677888, 0, true⟩) (by decide +kernel) c4_B1b_sub_137_p9 c4_B1b_sub_137_p10) c4_B1b_sub_137_p11)))

private theorem c4_B1b_sub_138_p0 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231264648101233005954299068416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14617003 14617003) (.lf 15714301 16269959)) (.spT (.lf 14608012 14608012) (.lf 15706628 16262286))) (.lf 21841618 21841618)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_138_p1 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231264648101233005954299068416, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14599064 14599064) (.lf 15701052 16254673)) (.spT (.lf 14590158 14590158) (.lf 15693400 16247022))) (.lf 21832596 21832596)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_138_p2 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27624910 27624910) (.lf 29844911 30926735)) (.spT (.lf 27622989 27622989) (.lf 29844911 30926735))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_138_p3 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231419390606143678488661458944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14581294 14581294) (.lf 15683639 16236627)) (.spT (.lf 14572473 14572473) (.lf 15683639 16228962))) (.lf 21823775 21823775)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_138_p4 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231419390606143678488661458944, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14563693 14563693) (.lf 15675981 16221409)) (.spT (.lf 14554954 14554954) (.lf 15668323 16213751))) (.lf 21815151 21815151)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_138_p5 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27621292 27621292) (.lf 29844911 30914923)) (.spT (.lf 27619818 27619818) (.lf 29859491 30914923))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_138_p6 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231574133111054351023023849472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14546257 14546257) (.lf 15660676 16206382)) (.spT (.lf 14537602 14537602) (.lf 15660676 16198728))) (.lf 21806725 21806725)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_138_p7 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231574133111054351023023849472, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14528987 14528987) (.lf 15637721 16182091)) (.spT (.lf 14520413 14520413) (.lf 15637721 16182091))) (.lf 21798495 21798495)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_138_p8 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27618566 27618566) (.lf 29859491 30918334)) (.spT (.lf 27617534 27617534) (.lf 29859491 30918334))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_138_p9 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231728875615965023557386240000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14511881 14511881) (.lf 15630074 16171725)) (.spT (.lf 14503389 14503389) (.lf 15622427 16156432))) (.lf 21790458 21790458)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_138_p10 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231728875615965023557386240000, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14494937 14494937) (.lf 15618939 16153577)) (.spT (.lf 14486526 14486526) (.lf 15611327 16145966))) (.lf 21782615 21782615)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_138_p11 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27616721 27616721) (.lf 29874064 30921101)) (.spT (.lf 27616126 27616126) (.lf 29874064 30921101))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_138 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14617003 14617003) (.lf 15714301 16269959)) (.spT (.lf 14608012 14608012) (.lf 15706628 16262286))) (.lf 21841618 21841618)) (.spT (.spC (.spT (.lf 14599064 14599064) (.lf 15701052 16254673)) (.spT (.lf 14590158 14590158) (.lf 15693400 16247022))) (.lf 21832596 21832596))) (.spC (.spT (.lf 27624910 27624910) (.lf 29844911 30926735)) (.spT (.lf 27622989 27622989) (.lf 29844911 30926735)))) (.spT (.spC (.spT (.spC (.spT (.lf 14581294 14581294) (.lf 15683639 16236627)) (.spT (.lf 14572473 14572473) (.lf 15683639 16228962))) (.lf 21823775 21823775)) (.spT (.spC (.spT (.lf 14563693 14563693) (.lf 15675981 16221409)) (.spT (.lf 14554954 14554954) (.lf 15668323 16213751))) (.lf 21815151 21815151))) (.spC (.spT (.lf 27621292 27621292) (.lf 29844911 30914923)) (.spT (.lf 27619818 27619818) (.lf 29859491 30914923))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14546257 14546257) (.lf 15660676 16206382)) (.spT (.lf 14537602 14537602) (.lf 15660676 16198728))) (.lf 21806725 21806725)) (.spT (.spC (.spT (.lf 14528987 14528987) (.lf 15637721 16182091)) (.spT (.lf 14520413 14520413) (.lf 15637721 16182091))) (.lf 21798495 21798495))) (.spC (.spT (.lf 27618566 27618566) (.lf 29859491 30918334)) (.spT (.lf 27617534 27617534) (.lf 29859491 30918334)))) (.spT (.spC (.spT (.spC (.spT (.lf 14511881 14511881) (.lf 15630074 16171725)) (.spT (.lf 14503389 14503389) (.lf 15622427 16156432))) (.lf 21790458 21790458)) (.spT (.spC (.spT (.lf 14494937 14494937) (.lf 15618939 16153577)) (.spT (.lf 14486526 14486526) (.lf 15611327 16145966))) (.lf 21782615 21782615))) (.spC (.spT (.lf 27616721 27616721) (.lf 29874064 30921101)) (.spT (.lf 27616126 27616126) (.lf 29874064 30921101)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231264648101233005954299068416, 0, true⟩) (by decide +kernel) c4_B1b_sub_138_p0 c4_B1b_sub_138_p1) c4_B1b_sub_138_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231419390606143678488661458944, 0, true⟩) (by decide +kernel) c4_B1b_sub_138_p3 c4_B1b_sub_138_p4) c4_B1b_sub_138_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231574133111054351023023849472, 0, true⟩) (by decide +kernel) c4_B1b_sub_138_p6 c4_B1b_sub_138_p7) c4_B1b_sub_138_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231728875615965023557386240000, 0, true⟩) (by decide +kernel) c4_B1b_sub_138_p9 c4_B1b_sub_138_p10) c4_B1b_sub_138_p11)))

private theorem c4_B1b_sub_139_p0 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231883618120875696091748630528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14478155 14478155) (.lf 15607668 16136939)) (.spT (.lf 14469823 14469823) (.lf 15600065 16121734))) (.lf 21774964 21774964)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_139_p1 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231883618120875696091748630528, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14461532 14461532) (.lf 15592463 16118953)) (.spT (.lf 14453281 14453281) (.lf 15584861 16111351))) (.lf 21767503 21767503)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_139_p2 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27615748 27615748) (.lf 29880882 30912649)) (.spT (.lf 27615585 27615585) (.lf 29895501 30927268))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_139_p3 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14445069 14445069) (.lf 15584853 16101081)) (.spT (.lf 14436896 14436896) (.lf 15577255 16093482))) (.lf 21760232 21760232)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_139_p4 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14428763 14428763) (.lf 15569663 16085941)) (.spT (.lf 14420669 14420669) (.lf 15562068 16078346))) (.lf 21753149 21753149)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_139_p5 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27615636 27615636) (.lf 29895522 30915390)) (.spT (.lf 27615900 27615900) (.lf 29910134 30930002))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_139_p6 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14412614 14412614) (.lf 15554481 16067996)) (.spT (.lf 14404597 14404597) (.lf 15546890 16060405))) (.lf 21746253 21746253)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_139_p7 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14396619 14396619) (.lf 15539306 16051470)) (.spT (.lf 14388680 14388680) (.lf 15531718 16043883))) (.lf 21739543 21739543)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_139_p8 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27616376 27616376) (.lf 29910134 30918202)) (.spT (.lf 27617062 27617062) (.lf 29924746 30932814))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_139_p9 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14380779 14380779) (.lf 15531722 16036349)) (.spT (.lf 14372917 14372917) (.lf 15531722 16036349))) (.lf 21733018 21733018)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_139_p10 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14365092 14365092) (.lf 15516554 16019777)) (.spT (.lf 14357306 14357306) (.lf 15516554 16012193))) (.lf 21726676 21726676)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_139_p11 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27617958 27617958) (.lf 29924746 30932814)) (.spT (.lf 27619061 27619061) (.lf 29939357 30932814))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_139 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14478155 14478155) (.lf 15607668 16136939)) (.spT (.lf 14469823 14469823) (.lf 15600065 16121734))) (.lf 21774964 21774964)) (.spT (.spC (.spT (.lf 14461532 14461532) (.lf 15592463 16118953)) (.spT (.lf 14453281 14453281) (.lf 15584861 16111351))) (.lf 21767503 21767503))) (.spC (.spT (.lf 27615748 27615748) (.lf 29880882 30912649)) (.spT (.lf 27615585 27615585) (.lf 29895501 30927268)))) (.spT (.spC (.spT (.spC (.spT (.lf 14445069 14445069) (.lf 15584853 16101081)) (.spT (.lf 14436896 14436896) (.lf 15577255 16093482))) (.lf 21760232 21760232)) (.spT (.spC (.spT (.lf 14428763 14428763) (.lf 15569663 16085941)) (.spT (.lf 14420669 14420669) (.lf 15562068 16078346))) (.lf 21753149 21753149))) (.spC (.spT (.lf 27615636 27615636) (.lf 29895522 30915390)) (.spT (.lf 27615900 27615900) (.lf 29910134 30930002))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14412614 14412614) (.lf 15554481 16067996)) (.spT (.lf 14404597 14404597) (.lf 15546890 16060405))) (.lf 21746253 21746253)) (.spT (.spC (.spT (.lf 14396619 14396619) (.lf 15539306 16051470)) (.spT (.lf 14388680 14388680) (.lf 15531718 16043883))) (.lf 21739543 21739543))) (.spC (.spT (.lf 27616376 27616376) (.lf 29910134 30918202)) (.spT (.lf 27617062 27617062) (.lf 29924746 30932814)))) (.spT (.spC (.spT (.spC (.spT (.lf 14380779 14380779) (.lf 15531722 16036349)) (.spT (.lf 14372917 14372917) (.lf 15531722 16036349))) (.lf 21733018 21733018)) (.spT (.spC (.spT (.lf 14365092 14365092) (.lf 15516554 16019777)) (.spT (.lf 14357306 14357306) (.lf 15516554 16012193))) (.lf 21726676 21726676))) (.spC (.spT (.lf 27617958 27617958) (.lf 29924746 30932814)) (.spT (.lf 27619061 27619061) (.lf 29939357 30932814)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231883618120875696091748630528, 0, true⟩) (by decide +kernel) c4_B1b_sub_139_p0 c4_B1b_sub_139_p1) c4_B1b_sub_139_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩) (by decide +kernel) c4_B1b_sub_139_p3 c4_B1b_sub_139_p4) c4_B1b_sub_139_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩) (by decide +kernel) c4_B1b_sub_139_p6 c4_B1b_sub_139_p7) c4_B1b_sub_139_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩) (by decide +kernel) c4_B1b_sub_139_p9 c4_B1b_sub_139_p10) c4_B1b_sub_139_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14766769 14766769) (.lf 15838603 16421118)) (.spT (.lf 14757075 14757075) (.lf 15830873 16413388))) (.lf 21921146 21921146)) (.spT (.spC (.spT (.lf 14747427 14747427) (.lf 15825306 16405708)) (.spT (.lf 14737823 14737823) (.lf 15817597 16390291))) (.lf 21910476 21910476))) (.spC (.spT (.lf 27648530 27648530) (.lf 29815652 30933276)) (.spT (.lf 27644761 27644761) (.lf 29815652 30933276)))) (.spT (.spC (.spT (.spC (.spT (.lf 14728265 14728265) (.lf 15807672 16386899)) (.spT (.lf 14718751 14718751) (.lf 15799957 16371469))) (.lf 21900017 21900017)) (.spT (.spC (.spT (.lf 14709282 14709282) (.lf 15792242 16368703)) (.spT (.lf 14699857 14699857) (.lf 15784527 16353273))) (.lf 21889768 21889768))) (.spC (.spT (.lf 27641229 27641229) (.lf 29823177 30940601)) (.spT (.lf 27637932 27637932) (.lf 29823177 30940601))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14690477 14690477) (.lf 15773529 16344799)) (.spT (.lf 14681140 14681140) (.lf 15773529 16344799))) (.lf 21879728 21879728)) (.spT (.spC (.spT (.lf 14671847 14671847) (.lf 15752681 16324058)) (.spT (.lf 14662599 14662599) (.lf 15752681 16316373))) (.lf 21869894 21869894))) (.spC (.spT (.lf 27634867 27634867) (.lf 29830310 30935892)) (.spT (.lf 27632034 27632034) (.lf 29815723 30921305)))) (.spT (.spC (.spT (.spC (.spT (.lf 14653393 14653393) (.lf 15746689 16304327)) (.spT (.lf 14644231 14644231) (.lf 15739007 16296646))) (.lf 21860265 21860265)) (.spT (.spC (.spT (.lf 14635112 14635112) (.lf 15731315 16289007)) (.spT (.lf 14626036 14626036) (.lf 15723637 16281329))) (.lf 21850840 21850840))) (.spC (.spT (.lf 27629431 27629431) (.lf 29826802 30924098)) (.spT (.lf 27627057 27627057) (.lf 29841366 30924098)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14617003 14617003) (.lf 15714301 16269959)) (.spT (.lf 14608012 14608012) (.lf 15706628 16262286))) (.lf 21841618 21841618)) (.spT (.spC (.spT (.lf 14599064 14599064) (.lf 15701052 16254673)) (.spT (.lf 14590158 14590158) (.lf 15693400 16247022))) (.lf 21832596 21832596))) (.spC (.spT (.lf 27624910 27624910) (.lf 29844911 30926735)) (.spT (.lf 27622989 27622989) (.lf 29844911 30926735)))) (.spT (.spC (.spT (.spC (.spT (.lf 14581294 14581294) (.lf 15683639 16236627)) (.spT (.lf 14572473 14572473) (.lf 15683639 16228962))) (.lf 21823775 21823775)) (.spT (.spC (.spT (.lf 14563693 14563693) (.lf 15675981 16221409)) (.spT (.lf 14554954 14554954) (.lf 15668323 16213751))) (.lf 21815151 21815151))) (.spC (.spT (.lf 27621292 27621292) (.lf 29844911 30914923)) (.spT (.lf 27619818 27619818) (.lf 29859491 30914923))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14546257 14546257) (.lf 15660676 16206382)) (.spT (.lf 14537602 14537602) (.lf 15660676 16198728))) (.lf 21806725 21806725)) (.spT (.spC (.spT (.lf 14528987 14528987) (.lf 15637721 16182091)) (.spT (.lf 14520413 14520413) (.lf 15637721 16182091))) (.lf 21798495 21798495))) (.spC (.spT (.lf 27618566 27618566) (.lf 29859491 30918334)) (.spT (.lf 27617534 27617534) (.lf 29859491 30918334)))) (.spT (.spC (.spT (.spC (.spT (.lf 14511881 14511881) (.lf 15630074 16171725)) (.spT (.lf 14503389 14503389) (.lf 15622427 16156432))) (.lf 21790458 21790458)) (.spT (.spC (.spT (.lf 14494937 14494937) (.lf 15618939 16153577)) (.spT (.lf 14486526 14486526) (.lf 15611327 16145966))) (.lf 21782615 21782615))) (.spC (.spT (.lf 27616721 27616721) (.lf 29874064 30921101)) (.spT (.lf 27616126 27616126) (.lf 29874064 30921101)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14478155 14478155) (.lf 15607668 16136939)) (.spT (.lf 14469823 14469823) (.lf 15600065 16121734))) (.lf 21774964 21774964)) (.spT (.spC (.spT (.lf 14461532 14461532) (.lf 15592463 16118953)) (.spT (.lf 14453281 14453281) (.lf 15584861 16111351))) (.lf 21767503 21767503))) (.spC (.spT (.lf 27615748 27615748) (.lf 29880882 30912649)) (.spT (.lf 27615585 27615585) (.lf 29895501 30927268)))) (.spT (.spC (.spT (.spC (.spT (.lf 14445069 14445069) (.lf 15584853 16101081)) (.spT (.lf 14436896 14436896) (.lf 15577255 16093482))) (.lf 21760232 21760232)) (.spT (.spC (.spT (.lf 14428763 14428763) (.lf 15569663 16085941)) (.spT (.lf 14420669 14420669) (.lf 15562068 16078346))) (.lf 21753149 21753149))) (.spC (.spT (.lf 27615636 27615636) (.lf 29895522 30915390)) (.spT (.lf 27615900 27615900) (.lf 29910134 30930002))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14412614 14412614) (.lf 15554481 16067996)) (.spT (.lf 14404597 14404597) (.lf 15546890 16060405))) (.lf 21746253 21746253)) (.spT (.spC (.spT (.lf 14396619 14396619) (.lf 15539306 16051470)) (.spT (.lf 14388680 14388680) (.lf 15531718 16043883))) (.lf 21739543 21739543))) (.spC (.spT (.lf 27616376 27616376) (.lf 29910134 30918202)) (.spT (.lf 27617062 27617062) (.lf 29924746 30932814)))) (.spT (.spC (.spT (.spC (.spT (.lf 14380779 14380779) (.lf 15531722 16036349)) (.spT (.lf 14372917 14372917) (.lf 15531722 16036349))) (.lf 21733018 21733018)) (.spT (.spC (.spT (.lf 14365092 14365092) (.lf 15516554 16019777)) (.spT (.lf 14357306 14357306) (.lf 15516554 16012193))) (.lf 21726676 21726676))) (.spC (.spT (.lf 27617958 27617958) (.lf 29924746 30932814)) (.spT (.lf 27619061 27619061) (.lf 29939357 30932814)))))) = true) :=
  ⟨c4_B1b_sub_137, c4_B1b_sub_138, c4_B1b_sub_139⟩
