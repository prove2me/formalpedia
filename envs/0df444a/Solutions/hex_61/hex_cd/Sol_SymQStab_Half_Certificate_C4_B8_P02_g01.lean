-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P02_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:14:39.591122+00:00
-- url     : https://prove2.me/submissions/045f3844-5b89-4dfc-bb58-a0f034ca74a5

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
import Definitions.hex_f8.hex_aa.Def_YuHalf_Cert_Data_C4_B8_Base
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

private theorem c4_B8_sub_60_p0 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13827939 19469056) (.lf 16017884 22597549)) (.spT (.lf 13807752 19426855) (.lf 15994500 22550781))) (.lf 20433052 28840704)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_60_p1 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13787546 19389526) (.lf 15971094 22508880)) (.spT (.lf 13742944 19345867) (.lf 15955527 22462181))) (.lf 20403150 28741031)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_60_p2 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13691686 19273932) (.lf 15932144 22416796)) (.spT (.lf 13709428 19238174) (.lf 15916615 22377975))) (.lf 20353391 28641513)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_60_p3 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13658324 19193590) (.lf 15893323 22328797)) (.spT (.lf 13631674 19122210) (.lf 15862311 22282280))) (.lf 20323606 28552157)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_60_p4 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13625066 19105882) (.lf 15854622 22233454)) (.spT (.lf 13598455 19065541) (.lf 15823656 22187005))) (.lf 20293917 28463205)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_60_p5 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13585201 19001664) (.lf 15808234 22150961)) (.spT (.lf 13571921 18958384) (.lf 15792781 22104602))) (.lf 20254319 28384010)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_60_p6 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13552066 18922667) (.lf 15769677 22064282)) (.spT (.lf 13532185 18881008) (.lf 15746543 22018014))) (.lf 20214798 28285169)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_60_p7 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13517223 18846756) (.lf 15729133 21980294)) (.spT (.lf 13504061 18803860) (.lf 15713817 21934347))) (.lf 20175354 28206282)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_60_p8 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13486155 18767307) (.lf 15692981 21893643)) (.spT (.lf 13411706 18739629) (.lf 15677611 21862903))) (.lf 20146037 28108740)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_60_p9 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13449273 18701883) (.lf 15650063 21819669)) (.spT (.lf 13449273 18717433) (.lf 15650063 21774086))) (.lf 20116555 28030121)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_60_p10 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13429582 18682908) (.lf 15627150 21735086)) (.spT (.lf 13342580 18582394) (.lf 15596806 21689570))) (.lf 20087102 27951617)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_60_p11 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13281529 18500756) (.lf 15596658 21668827)) (.spT (.lf 13255739 18453909) (.lf 15566373 21615829))) (.lf 20047907 27873229)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_60_p12 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13236419 18427469) (.lf 15543685 21584780)) (.spT (.lf 13223544 18385180) (.lf 15528565 21539419))) (.lf 20018688 27795259)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_60_p13 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13204192 18356358) (.lf 15505840 21505982)) (.spT (.lf 13191335 18314130) (.lf 15490742 21460687))) (.lf 19989392 27707372)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_60_p14 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13184840 18286611) (.lf 15483115 21431619)) (.spT (.lf 13159164 18247507) (.lf 15452963 21386391))) (.lf 19960097 27638997)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_60_p15 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13146301 18212763) (.lf 15437858 21348578)) (.spT (.lf 13133488 18178203) (.lf 15422811 21310961))) (.lf 19921150 27551367)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_60 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13827939 19469056) (.lf 16017884 22597549)) (.spT (.lf 13807752 19426855) (.lf 15994500 22550781))) (.lf 20433052 28840704)) (.spT (.spC (.spT (.lf 13787546 19389526) (.lf 15971094 22508880)) (.spT (.lf 13742944 19345867) (.lf 15955527 22462181))) (.lf 20403150 28741031))) (.spC (.spT (.spC (.spT (.lf 13691686 19273932) (.lf 15932144 22416796)) (.spT (.lf 13709428 19238174) (.lf 15916615 22377975))) (.lf 20353391 28641513)) (.spT (.spC (.spT (.lf 13658324 19193590) (.lf 15893323 22328797)) (.spT (.lf 13631674 19122210) (.lf 15862311 22282280))) (.lf 20323606 28552157)))) (.spC (.spC (.spT (.spC (.spT (.lf 13625066 19105882) (.lf 15854622 22233454)) (.spT (.lf 13598455 19065541) (.lf 15823656 22187005))) (.lf 20293917 28463205)) (.spT (.spC (.spT (.lf 13585201 19001664) (.lf 15808234 22150961)) (.spT (.lf 13571921 18958384) (.lf 15792781 22104602))) (.lf 20254319 28384010))) (.spC (.spT (.spC (.spT (.lf 13552066 18922667) (.lf 15769677 22064282)) (.spT (.lf 13532185 18881008) (.lf 15746543 22018014))) (.lf 20214798 28285169)) (.spT (.spC (.spT (.lf 13517223 18846756) (.lf 15729133 21980294)) (.spT (.lf 13504061 18803860) (.lf 15713817 21934347))) (.lf 20175354 28206282))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13486155 18767307) (.lf 15692981 21893643)) (.spT (.lf 13411706 18739629) (.lf 15677611 21862903))) (.lf 20146037 28108740)) (.spT (.spC (.spT (.lf 13449273 18701883) (.lf 15650063 21819669)) (.spT (.lf 13449273 18717433) (.lf 15650063 21774086))) (.lf 20116555 28030121))) (.spC (.spT (.spC (.spT (.lf 13429582 18682908) (.lf 15627150 21735086)) (.spT (.lf 13342580 18582394) (.lf 15596806 21689570))) (.lf 20087102 27951617)) (.spT (.spC (.spT (.lf 13281529 18500756) (.lf 15596658 21668827)) (.spT (.lf 13255739 18453909) (.lf 15566373 21615829))) (.lf 20047907 27873229)))) (.spC (.spC (.spT (.spC (.spT (.lf 13236419 18427469) (.lf 15543685 21584780)) (.spT (.lf 13223544 18385180) (.lf 15528565 21539419))) (.lf 20018688 27795259)) (.spT (.spC (.spT (.lf 13204192 18356358) (.lf 15505840 21505982)) (.spT (.lf 13191335 18314130) (.lf 15490742 21460687))) (.lf 19989392 27707372))) (.spC (.spT (.spC (.spT (.lf 13184840 18286611) (.lf 15483115 21431619)) (.spT (.lf 13159164 18247507) (.lf 15452963 21386391))) (.lf 19960097 27638997)) (.spT (.spC (.spT (.lf 13146301 18212763) (.lf 15437858 21348578)) (.spT (.lf 13133488 18178203) (.lf 15422811 21310961))) (.lf 19921150 27551367)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) c4_B8_sub_60_p0 c4_B8_sub_60_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) c4_B8_sub_60_p2 c4_B8_sub_60_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) c4_B8_sub_60_p4 c4_B8_sub_60_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) c4_B8_sub_60_p6 c4_B8_sub_60_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) c4_B8_sub_60_p8 c4_B8_sub_60_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) c4_B8_sub_60_p10 c4_B8_sub_60_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) c4_B8_sub_60_p12 c4_B8_sub_60_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) c4_B8_sub_60_p14 c4_B8_sub_60_p15))))

private theorem c4_B8_sub_61_p0 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13124039 18149135) (.lf 15411716 21279640)) (.spT (.lf 13104843 18108629) (.lf 15389173 21234555))) (.lf 19897113 27474945)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_61_p1 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13092045 18080649) (.lf 15374145 21203522)) (.spT (.lf 13079266 18046181) (.lf 15359138 21166006))) (.lf 19867981 27397260)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_61_p2 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13066518 18017484) (.lf 15344168 21134269)) (.spT (.lf 13053752 17983050) (.lf 15329177 21096789))) (.lf 19848617 27329465)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_61_p3 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13034652 17946954) (.lf 15306747 21056137)) (.spT (.lf 13021910 17920068) (.lf 15291785 21026212))) (.lf 19809888 27261689)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_61_p4 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13009231 17881847) (.lf 15276895 20984966)) (.spT (.lf 12996502 17854987) (.lf 15261947 20955070))) (.lf 19790598 27184476)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_61_p5 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12990193 17827883) (.lf 15254538 20926461)) (.spT (.lf 12971127 17787652) (.lf 15232149 20881683))) (.lf 19761637 27116899)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_61_p6 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12958488 17752446) (.lf 15217307 20843461)) (.spT (.lf 12945796 17725665) (.lf 15202402 20813653))) (.lf 24203405 33206215)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_61_p7 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12933153 17697094) (.lf 15187556 20782067)) (.spT (.lf 12920474 17670339) (.lf 15172667 20752287))) (.lf 24179769 33132747)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_61_p8 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12907754 17637143) (.lf 15157729 20716057)) (.spT (.lf 12888762 17560249) (.lf 15135428 20693755))) (.lf 24144117 33055962)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_61_p9 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12888830 17573023) (.lf 15135507 20647423)) (.spT (.lf 12817117 17487269) (.lf 15120654 20617717))) (.lf 24120550 32982710)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_61_p10 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12852512 17502869) (.lf 15092858 20568606)) (.spT (.lf 12793556 17429230) (.lf 15092858 20553924))) (.lf 24238702 33060094)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_61_p11 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12781062 17400571) (.lf 15078119 20522213)) (.spT (.lf 12814981 17377309) (.lf 15048785 20492878))) (.lf 24215031 32986835)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_61_p12 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12802466 17343690) (.lf 15034088 20456217)) (.spT (.lf 12737529 17315901) (.lf 15026762 20426910))) (.lf 24191383 32923320)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_61_p13 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12731306 17280767) (.lf 15019421 20390256)) (.spT (.lf 12718897 17254520) (.lf 15004782 20360979))) (.lf 24167782 32859835)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_61_p14 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12712669 17242145) (.lf 14997434 20347083)) (.spT (.lf 12700278 17201319) (.lf 14982817 20303231))) (.lf 24132403 32783790)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_61_p15 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12687882 17182375) (.lf 14968192 20281258)) (.spT (.lf 12669314 17150402) (.lf 14946288 20244750))) (.lf 24108848 32720429)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_61 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13124039 18149135) (.lf 15411716 21279640)) (.spT (.lf 13104843 18108629) (.lf 15389173 21234555))) (.lf 19897113 27474945)) (.spT (.spC (.spT (.lf 13092045 18080649) (.lf 15374145 21203522)) (.spT (.lf 13079266 18046181) (.lf 15359138 21166006))) (.lf 19867981 27397260))) (.spC (.spT (.spC (.spT (.lf 13066518 18017484) (.lf 15344168 21134269)) (.spT (.lf 13053752 17983050) (.lf 15329177 21096789))) (.lf 19848617 27329465)) (.spT (.spC (.spT (.lf 13034652 17946954) (.lf 15306747 21056137)) (.spT (.lf 13021910 17920068) (.lf 15291785 21026212))) (.lf 19809888 27261689)))) (.spC (.spC (.spT (.spC (.spT (.lf 13009231 17881847) (.lf 15276895 20984966)) (.spT (.lf 12996502 17854987) (.lf 15261947 20955070))) (.lf 19790598 27184476)) (.spT (.spC (.spT (.lf 12990193 17827883) (.lf 15254538 20926461)) (.spT (.lf 12971127 17787652) (.lf 15232149 20881683))) (.lf 19761637 27116899))) (.spC (.spT (.spC (.spT (.lf 12958488 17752446) (.lf 15217307 20843461)) (.spT (.lf 12945796 17725665) (.lf 15202402 20813653))) (.lf 24203405 33206215)) (.spT (.spC (.spT (.lf 12933153 17697094) (.lf 15187556 20782067)) (.spT (.lf 12920474 17670339) (.lf 15172667 20752287))) (.lf 24179769 33132747))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12907754 17637143) (.lf 15157729 20716057)) (.spT (.lf 12888762 17560249) (.lf 15135428 20693755))) (.lf 24144117 33055962)) (.spT (.spC (.spT (.lf 12888830 17573023) (.lf 15135507 20647423)) (.spT (.lf 12817117 17487269) (.lf 15120654 20617717))) (.lf 24120550 32982710))) (.spC (.spT (.spC (.spT (.lf 12852512 17502869) (.lf 15092858 20568606)) (.spT (.lf 12793556 17429230) (.lf 15092858 20553924))) (.lf 24238702 33060094)) (.spT (.spC (.spT (.lf 12781062 17400571) (.lf 15078119 20522213)) (.spT (.lf 12814981 17377309) (.lf 15048785 20492878))) (.lf 24215031 32986835)))) (.spC (.spC (.spT (.spC (.spT (.lf 12802466 17343690) (.lf 15034088 20456217)) (.spT (.lf 12737529 17315901) (.lf 15026762 20426910))) (.lf 24191383 32923320)) (.spT (.spC (.spT (.lf 12731306 17280767) (.lf 15019421 20390256)) (.spT (.lf 12718897 17254520) (.lf 15004782 20360979))) (.lf 24167782 32859835))) (.spC (.spT (.spC (.spT (.lf 12712669 17242145) (.lf 14997434 20347083)) (.spT (.lf 12700278 17201319) (.lf 14982817 20303231))) (.lf 24132403 32783790)) (.spT (.spC (.spT (.lf 12687882 17182375) (.lf 14968192 20281258)) (.spT (.lf 12669314 17150402) (.lf 14946288 20244750))) (.lf 24108848 32720429)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) c4_B8_sub_61_p0 c4_B8_sub_61_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) c4_B8_sub_61_p2 c4_B8_sub_61_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) c4_B8_sub_61_p4 c4_B8_sub_61_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) c4_B8_sub_61_p6 c4_B8_sub_61_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) c4_B8_sub_61_p8 c4_B8_sub_61_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) c4_B8_sub_61_p10 c4_B8_sub_61_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) c4_B8_sub_61_p12 c4_B8_sub_61_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) c4_B8_sub_61_p14 c4_B8_sub_61_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13827939 19469056) (.lf 16017884 22597549)) (.spT (.lf 13807752 19426855) (.lf 15994500 22550781))) (.lf 20433052 28840704)) (.spT (.spC (.spT (.lf 13787546 19389526) (.lf 15971094 22508880)) (.spT (.lf 13742944 19345867) (.lf 15955527 22462181))) (.lf 20403150 28741031))) (.spC (.spT (.spC (.spT (.lf 13691686 19273932) (.lf 15932144 22416796)) (.spT (.lf 13709428 19238174) (.lf 15916615 22377975))) (.lf 20353391 28641513)) (.spT (.spC (.spT (.lf 13658324 19193590) (.lf 15893323 22328797)) (.spT (.lf 13631674 19122210) (.lf 15862311 22282280))) (.lf 20323606 28552157)))) (.spC (.spC (.spT (.spC (.spT (.lf 13625066 19105882) (.lf 15854622 22233454)) (.spT (.lf 13598455 19065541) (.lf 15823656 22187005))) (.lf 20293917 28463205)) (.spT (.spC (.spT (.lf 13585201 19001664) (.lf 15808234 22150961)) (.spT (.lf 13571921 18958384) (.lf 15792781 22104602))) (.lf 20254319 28384010))) (.spC (.spT (.spC (.spT (.lf 13552066 18922667) (.lf 15769677 22064282)) (.spT (.lf 13532185 18881008) (.lf 15746543 22018014))) (.lf 20214798 28285169)) (.spT (.spC (.spT (.lf 13517223 18846756) (.lf 15729133 21980294)) (.spT (.lf 13504061 18803860) (.lf 15713817 21934347))) (.lf 20175354 28206282))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13486155 18767307) (.lf 15692981 21893643)) (.spT (.lf 13411706 18739629) (.lf 15677611 21862903))) (.lf 20146037 28108740)) (.spT (.spC (.spT (.lf 13449273 18701883) (.lf 15650063 21819669)) (.spT (.lf 13449273 18717433) (.lf 15650063 21774086))) (.lf 20116555 28030121))) (.spC (.spT (.spC (.spT (.lf 13429582 18682908) (.lf 15627150 21735086)) (.spT (.lf 13342580 18582394) (.lf 15596806 21689570))) (.lf 20087102 27951617)) (.spT (.spC (.spT (.lf 13281529 18500756) (.lf 15596658 21668827)) (.spT (.lf 13255739 18453909) (.lf 15566373 21615829))) (.lf 20047907 27873229)))) (.spC (.spC (.spT (.spC (.spT (.lf 13236419 18427469) (.lf 15543685 21584780)) (.spT (.lf 13223544 18385180) (.lf 15528565 21539419))) (.lf 20018688 27795259)) (.spT (.spC (.spT (.lf 13204192 18356358) (.lf 15505840 21505982)) (.spT (.lf 13191335 18314130) (.lf 15490742 21460687))) (.lf 19989392 27707372))) (.spC (.spT (.spC (.spT (.lf 13184840 18286611) (.lf 15483115 21431619)) (.spT (.lf 13159164 18247507) (.lf 15452963 21386391))) (.lf 19960097 27638997)) (.spT (.spC (.spT (.lf 13146301 18212763) (.lf 15437858 21348578)) (.spT (.lf 13133488 18178203) (.lf 15422811 21310961))) (.lf 19921150 27551367)))))) = true) ∧
    (evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13124039 18149135) (.lf 15411716 21279640)) (.spT (.lf 13104843 18108629) (.lf 15389173 21234555))) (.lf 19897113 27474945)) (.spT (.spC (.spT (.lf 13092045 18080649) (.lf 15374145 21203522)) (.spT (.lf 13079266 18046181) (.lf 15359138 21166006))) (.lf 19867981 27397260))) (.spC (.spT (.spC (.spT (.lf 13066518 18017484) (.lf 15344168 21134269)) (.spT (.lf 13053752 17983050) (.lf 15329177 21096789))) (.lf 19848617 27329465)) (.spT (.spC (.spT (.lf 13034652 17946954) (.lf 15306747 21056137)) (.spT (.lf 13021910 17920068) (.lf 15291785 21026212))) (.lf 19809888 27261689)))) (.spC (.spC (.spT (.spC (.spT (.lf 13009231 17881847) (.lf 15276895 20984966)) (.spT (.lf 12996502 17854987) (.lf 15261947 20955070))) (.lf 19790598 27184476)) (.spT (.spC (.spT (.lf 12990193 17827883) (.lf 15254538 20926461)) (.spT (.lf 12971127 17787652) (.lf 15232149 20881683))) (.lf 19761637 27116899))) (.spC (.spT (.spC (.spT (.lf 12958488 17752446) (.lf 15217307 20843461)) (.spT (.lf 12945796 17725665) (.lf 15202402 20813653))) (.lf 24203405 33206215)) (.spT (.spC (.spT (.lf 12933153 17697094) (.lf 15187556 20782067)) (.spT (.lf 12920474 17670339) (.lf 15172667 20752287))) (.lf 24179769 33132747))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12907754 17637143) (.lf 15157729 20716057)) (.spT (.lf 12888762 17560249) (.lf 15135428 20693755))) (.lf 24144117 33055962)) (.spT (.spC (.spT (.lf 12888830 17573023) (.lf 15135507 20647423)) (.spT (.lf 12817117 17487269) (.lf 15120654 20617717))) (.lf 24120550 32982710))) (.spC (.spT (.spC (.spT (.lf 12852512 17502869) (.lf 15092858 20568606)) (.spT (.lf 12793556 17429230) (.lf 15092858 20553924))) (.lf 24238702 33060094)) (.spT (.spC (.spT (.lf 12781062 17400571) (.lf 15078119 20522213)) (.spT (.lf 12814981 17377309) (.lf 15048785 20492878))) (.lf 24215031 32986835)))) (.spC (.spC (.spT (.spC (.spT (.lf 12802466 17343690) (.lf 15034088 20456217)) (.spT (.lf 12737529 17315901) (.lf 15026762 20426910))) (.lf 24191383 32923320)) (.spT (.spC (.spT (.lf 12731306 17280767) (.lf 15019421 20390256)) (.spT (.lf 12718897 17254520) (.lf 15004782 20360979))) (.lf 24167782 32859835))) (.spC (.spT (.spC (.spT (.lf 12712669 17242145) (.lf 14997434 20347083)) (.spT (.lf 12700278 17201319) (.lf 14982817 20303231))) (.lf 24132403 32783790)) (.spT (.spC (.spT (.lf 12687882 17182375) (.lf 14968192 20281258)) (.spT (.lf 12669314 17150402) (.lf 14946288 20244750))) (.lf 24108848 32720429)))))) = true) :=
  ⟨c4_B8_sub_60, c4_B8_sub_61⟩
