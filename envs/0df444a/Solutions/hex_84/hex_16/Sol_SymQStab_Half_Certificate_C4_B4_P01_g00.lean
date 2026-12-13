-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P01_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:49:38.292577+00:00
-- url     : https://prove2.me/submissions/c819f4cd-3f0d-4f15-a8e5-b4a669d874b7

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_26_p0 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 17477564 23164719) (.lf 17477564 23164719)) (.lf 21719691 28764327)) (.spT (.spC (.lf 17358437 22885986) (.lf 17358437 22885986)) (.lf 21571650 28531692))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_26_p1 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 17239575 22776765) (.lf 17239575 22776765)) (.lf 21423938 28300124)) (.spT (.spC (.lf 17039181 22439901) (.lf 17039181 22439901)) (.lf 21278197 28091922))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_26_p2 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 16907327 22277642) (.spT (.lf 17169544 17169544) (.lf 16824772 22195087))) (.lf 21113541 27885927)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_26_p3 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17078495 17078495) (.lf 16759131 22088000)) (.spT (.lf 16988743 16988743) (.lf 16677458 21973659))) (.lf 20990070 27680142)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_26_p4 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16900262 16900262) (.lf 16628961 21887870)) (.spT (.lf 16813024 16813024) (.lf 16547764 21774195))) (.lf 20867715 27496451)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_26_p5 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16727004 16727004) (.lf 16483471 21690810)) (.spT (.lf 16642176 16642176) (.lf 16402828 21577910))) (.lf 20725620 27293457)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_26_p6 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16558516 16558516) (.lf 16338559 21491958)) (.spT (.lf 16475999 16475999) (.lf 16274423 21395755))) (.lf 20603894 27109802)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_26_p7 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩ ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16394602 16394602) (.lf 16210130 21296711)) (.spT (.lf 16314303 16314303) (.lf 16146994 21202007))) (.lf 20483521 26929242)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_26_p8 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16235079 16235079) (.lf 16099733 21126583)) (.spT (.lf 16156910 16156910) (.lf 16021274 21032432))) (.lf 20363849 26759765)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_26_p9 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16079773 16079773) (.lf 15957575 20938388)) (.spT (.lf 16003649 16003649) (.lf 15895423 20845160))) (.lf 20264707 26591223)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_26_p10 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15928517 15928517) (.lf 15841542 20767524)) (.spT (.lf 15854360 15854360) (.lf 15787476 20674838))) (.lf 20146781 26433806)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_26_p11 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15781157 15781157) (.lf 15724122 20606959)) (.spT (.lf 15708890 15708890) (.lf 15662998 20515273))) (.lf 20029078 26257252)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_26_p12 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15637542 15637542) (.lf 15601829 20435112)) (.spT (.lf 15567095 15567095) (.lf 15548606 20351477))) (.lf 19931412 26120504)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_26_p13 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15497532 15497532) (.lf 15495606 20277268)) (.spT (.lf 15428837 15428837) (.lf 15450208 20201606))) (.lf 19834375 25965245)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_26 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 17477564 23164719) (.lf 17477564 23164719)) (.lf 21719691 28764327)) (.spT (.spC (.lf 17358437 22885986) (.lf 17358437 22885986)) (.lf 21571650 28531692))) (.spC (.spT (.spC (.lf 17239575 22776765) (.lf 17239575 22776765)) (.lf 21423938 28300124)) (.spT (.spC (.lf 17039181 22439901) (.lf 17039181 22439901)) (.lf 21278197 28091922)))) (.spC (.spC (.spT (.spC (.lf 16907327 22277642) (.spT (.lf 17169544 17169544) (.lf 16824772 22195087))) (.lf 21113541 27885927)) (.spT (.spC (.spT (.lf 17078495 17078495) (.lf 16759131 22088000)) (.spT (.lf 16988743 16988743) (.lf 16677458 21973659))) (.lf 20990070 27680142))) (.spC (.spT (.spC (.spT (.lf 16900262 16900262) (.lf 16628961 21887870)) (.spT (.lf 16813024 16813024) (.lf 16547764 21774195))) (.lf 20867715 27496451)) (.spT (.spC (.spT (.lf 16727004 16727004) (.lf 16483471 21690810)) (.spT (.lf 16642176 16642176) (.lf 16402828 21577910))) (.lf 20725620 27293457))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16558516 16558516) (.lf 16338559 21491958)) (.spT (.lf 16475999 16475999) (.lf 16274423 21395755))) (.lf 20603894 27109802)) (.spT (.spC (.spT (.lf 16394602 16394602) (.lf 16210130 21296711)) (.spT (.lf 16314303 16314303) (.lf 16146994 21202007))) (.lf 20483521 26929242))) (.spC (.spT (.spC (.spT (.lf 16235079 16235079) (.lf 16099733 21126583)) (.spT (.lf 16156910 16156910) (.lf 16021274 21032432))) (.lf 20363849 26759765)) (.spT (.spC (.spT (.lf 16079773 16079773) (.lf 15957575 20938388)) (.spT (.lf 16003649 16003649) (.lf 15895423 20845160))) (.lf 20264707 26591223)))) (.spC (.spC (.spT (.spC (.spT (.lf 15928517 15928517) (.lf 15841542 20767524)) (.spT (.lf 15854360 15854360) (.lf 15787476 20674838))) (.lf 20146781 26433806)) (.spT (.spC (.spT (.lf 15781157 15781157) (.lf 15724122 20606959)) (.spT (.lf 15708890 15708890) (.lf 15662998 20515273))) (.lf 20029078 26257252))) (.spC (.spT (.spC (.spT (.lf 15637542 15637542) (.lf 15601829 20435112)) (.spT (.lf 15567095 15567095) (.lf 15548606 20351477))) (.lf 19931412 26120504)) (.spT (.spC (.spT (.lf 15497532 15497532) (.lf 15495606 20277268)) (.spT (.lf 15428837 15428837) (.lf 15450208 20201606))) (.lf 19834375 25965245)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩) (by decide +kernel) c4_B4_sub_26_p0 c4_B4_sub_26_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩) (by decide +kernel) c4_B4_sub_26_p2 c4_B4_sub_26_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩) (by decide +kernel) c4_B4_sub_26_p4 c4_B4_sub_26_p5))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩) (by decide +kernel) c4_B4_sub_26_p6 c4_B4_sub_26_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩) (by decide +kernel) c4_B4_sub_26_p8 c4_B4_sub_26_p9)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩) (by decide +kernel) c4_B4_sub_26_p10 c4_B4_sub_26_p11) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩) (by decide +kernel) c4_B4_sub_26_p12 c4_B4_sub_26_p13))))

private theorem c4_B4_sub_27_p0 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15360994 15360994) (.lf 15389054 20118488)) (.spT (.lf 15293986 15293986) (.lf 15336377 20050761))) (.lf 19726885 25813266)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_27_p1 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15227799 15227799) (.lf 15284177 19972197)) (.spT (.lf 15162417 15162417) (.lf 15231757 19889823))) (.lf 19630844 25669204)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_27_p2 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15097826 15097826) (.lf 15168360 19824461)) (.spT (.lf 15034012 15034012) (.lf 15124094 19750685))) (.lf 19535307 25535474)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_27_p3 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14970961 14970961) (.lf 15072999 19668906)) (.spT (.lf 14908658 14908658) (.lf 15014802 19596160))) (.lf 19459146 25402192)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_27_p4 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14847092 14847092) (.lf 14970838 19521428)) (.spT (.lf 14786249 14786249) (.lf 14927403 19463514))) (.lf 19364640 25270306)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_27_p5 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14726116 14726116) (.lf 14869136 19388612)) (.spT (.lf 14666681 14666681) (.lf 14840320 19330980))) (.lf 19270362 25138317)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_27_p6 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14607932 14607932) (.lf 14788306 19255852)) (.spT (.lf 14549858 14549858) (.lf 14744854 19197915))) (.lf 19176415 25006787)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_27_p7 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14492446 14492446) (.lf 14710395 19122391)) (.spT (.lf 14435685 14435685) (.lf 14653267 19065264))) (.lf 19101653 24885299)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_27_p8 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14379565 14379565) (.lf 14611744 18997904)) (.spT (.lf 12349556 16038564) (.lf 14569062 18940994))) (.lf 19028978 24767341)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_27_p9 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12313423 15986834) (.lf 14526434 18880772)) (.spT (.lf 12277383 15938616) (.lf 14483918 18824084))) (.lf 18954791 24656060)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_27_p10 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12238647 15880218) (.lf 14438220 18756582)) (.spT (.lf 12146696 15797292) (.lf 14396085 18693379))) (.lf 18881037 24526972)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_27_p11 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12113930 15716113) (.lf 14357250 18632429)) (.spT (.lf 12078370 15668481) (.lf 14315106 18576237))) (.lf 18789024 24416556)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_27_p12 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12046196 15618906) (.lf 14276973 18518916)) (.spT (.lf 12005042 15566103) (.lf 14228198 18456206))) (.lf 18733955 24307065)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_27_p13 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11950752 15498191) (.lf 14196717 18409628)) (.spT (.lf 11888230 15416896) (.lf 14155287 18347482))) (.lf 18660919 24206639)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_27_p14 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11853570 15369028) (.lf 14114018 18291071)) (.spT (.lf 11824687 15328001) (.lf 14079627 18242923))) (.lf 18588379 24106817)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_27_p15 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11790050 15281055) (.lf 14038385 18187439)) (.spT (.lf 11761280 15233336) (.lf 14004129 18132629))) (.lf 18515839 23998007)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_27 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15360994 15360994) (.lf 15389054 20118488)) (.spT (.lf 15293986 15293986) (.lf 15336377 20050761))) (.lf 19726885 25813266)) (.spT (.spC (.spT (.lf 15227799 15227799) (.lf 15284177 19972197)) (.spT (.lf 15162417 15162417) (.lf 15231757 19889823))) (.lf 19630844 25669204))) (.spC (.spT (.spC (.spT (.lf 15097826 15097826) (.lf 15168360 19824461)) (.spT (.lf 15034012 15034012) (.lf 15124094 19750685))) (.lf 19535307 25535474)) (.spT (.spC (.spT (.lf 14970961 14970961) (.lf 15072999 19668906)) (.spT (.lf 14908658 14908658) (.lf 15014802 19596160))) (.lf 19459146 25402192)))) (.spC (.spC (.spT (.spC (.spT (.lf 14847092 14847092) (.lf 14970838 19521428)) (.spT (.lf 14786249 14786249) (.lf 14927403 19463514))) (.lf 19364640 25270306)) (.spT (.spC (.spT (.lf 14726116 14726116) (.lf 14869136 19388612)) (.spT (.lf 14666681 14666681) (.lf 14840320 19330980))) (.lf 19270362 25138317))) (.spC (.spT (.spC (.spT (.lf 14607932 14607932) (.lf 14788306 19255852)) (.spT (.lf 14549858 14549858) (.lf 14744854 19197915))) (.lf 19176415 25006787)) (.spT (.spC (.spT (.lf 14492446 14492446) (.lf 14710395 19122391)) (.spT (.lf 14435685 14435685) (.lf 14653267 19065264))) (.lf 19101653 24885299))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14379565 14379565) (.lf 14611744 18997904)) (.spT (.lf 12349556 16038564) (.lf 14569062 18940994))) (.lf 19028978 24767341)) (.spT (.spC (.spT (.lf 12313423 15986834) (.lf 14526434 18880772)) (.spT (.lf 12277383 15938616) (.lf 14483918 18824084))) (.lf 18954791 24656060))) (.spC (.spT (.spC (.spT (.lf 12238647 15880218) (.lf 14438220 18756582)) (.spT (.lf 12146696 15797292) (.lf 14396085 18693379))) (.lf 18881037 24526972)) (.spT (.spC (.spT (.lf 12113930 15716113) (.lf 14357250 18632429)) (.spT (.lf 12078370 15668481) (.lf 14315106 18576237))) (.lf 18789024 24416556)))) (.spC (.spC (.spT (.spC (.spT (.lf 12046196 15618906) (.lf 14276973 18518916)) (.spT (.lf 12005042 15566103) (.lf 14228198 18456206))) (.lf 18733955 24307065)) (.spT (.spC (.spT (.lf 11950752 15498191) (.lf 14196717 18409628)) (.spT (.lf 11888230 15416896) (.lf 14155287 18347482))) (.lf 18660919 24206639))) (.spC (.spT (.spC (.spT (.lf 11853570 15369028) (.lf 14114018 18291071)) (.spT (.lf 11824687 15328001) (.lf 14079627 18242923))) (.lf 18588379 24106817)) (.spT (.spC (.spT (.lf 11790050 15281055) (.lf 14038385 18187439)) (.spT (.lf 11761280 15233336) (.lf 14004129 18132629))) (.lf 18515839 23998007)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩) (by decide +kernel) c4_B4_sub_27_p0 c4_B4_sub_27_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩) (by decide +kernel) c4_B4_sub_27_p2 c4_B4_sub_27_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩) (by decide +kernel) c4_B4_sub_27_p4 c4_B4_sub_27_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩) (by decide +kernel) c4_B4_sub_27_p6 c4_B4_sub_27_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩) (by decide +kernel) c4_B4_sub_27_p8 c4_B4_sub_27_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩) (by decide +kernel) c4_B4_sub_27_p10 c4_B4_sub_27_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩) (by decide +kernel) c4_B4_sub_27_p12 c4_B4_sub_27_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩) (by decide +kernel) c4_B4_sub_27_p14 c4_B4_sub_27_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 17477564 23164719) (.lf 17477564 23164719)) (.lf 21719691 28764327)) (.spT (.spC (.lf 17358437 22885986) (.lf 17358437 22885986)) (.lf 21571650 28531692))) (.spC (.spT (.spC (.lf 17239575 22776765) (.lf 17239575 22776765)) (.lf 21423938 28300124)) (.spT (.spC (.lf 17039181 22439901) (.lf 17039181 22439901)) (.lf 21278197 28091922)))) (.spC (.spC (.spT (.spC (.lf 16907327 22277642) (.spT (.lf 17169544 17169544) (.lf 16824772 22195087))) (.lf 21113541 27885927)) (.spT (.spC (.spT (.lf 17078495 17078495) (.lf 16759131 22088000)) (.spT (.lf 16988743 16988743) (.lf 16677458 21973659))) (.lf 20990070 27680142))) (.spC (.spT (.spC (.spT (.lf 16900262 16900262) (.lf 16628961 21887870)) (.spT (.lf 16813024 16813024) (.lf 16547764 21774195))) (.lf 20867715 27496451)) (.spT (.spC (.spT (.lf 16727004 16727004) (.lf 16483471 21690810)) (.spT (.lf 16642176 16642176) (.lf 16402828 21577910))) (.lf 20725620 27293457))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16558516 16558516) (.lf 16338559 21491958)) (.spT (.lf 16475999 16475999) (.lf 16274423 21395755))) (.lf 20603894 27109802)) (.spT (.spC (.spT (.lf 16394602 16394602) (.lf 16210130 21296711)) (.spT (.lf 16314303 16314303) (.lf 16146994 21202007))) (.lf 20483521 26929242))) (.spC (.spT (.spC (.spT (.lf 16235079 16235079) (.lf 16099733 21126583)) (.spT (.lf 16156910 16156910) (.lf 16021274 21032432))) (.lf 20363849 26759765)) (.spT (.spC (.spT (.lf 16079773 16079773) (.lf 15957575 20938388)) (.spT (.lf 16003649 16003649) (.lf 15895423 20845160))) (.lf 20264707 26591223)))) (.spC (.spC (.spT (.spC (.spT (.lf 15928517 15928517) (.lf 15841542 20767524)) (.spT (.lf 15854360 15854360) (.lf 15787476 20674838))) (.lf 20146781 26433806)) (.spT (.spC (.spT (.lf 15781157 15781157) (.lf 15724122 20606959)) (.spT (.lf 15708890 15708890) (.lf 15662998 20515273))) (.lf 20029078 26257252))) (.spC (.spT (.spC (.spT (.lf 15637542 15637542) (.lf 15601829 20435112)) (.spT (.lf 15567095 15567095) (.lf 15548606 20351477))) (.lf 19931412 26120504)) (.spT (.spC (.spT (.lf 15497532 15497532) (.lf 15495606 20277268)) (.spT (.lf 15428837 15428837) (.lf 15450208 20201606))) (.lf 19834375 25965245)))))) = true) ∧
    (evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15360994 15360994) (.lf 15389054 20118488)) (.spT (.lf 15293986 15293986) (.lf 15336377 20050761))) (.lf 19726885 25813266)) (.spT (.spC (.spT (.lf 15227799 15227799) (.lf 15284177 19972197)) (.spT (.lf 15162417 15162417) (.lf 15231757 19889823))) (.lf 19630844 25669204))) (.spC (.spT (.spC (.spT (.lf 15097826 15097826) (.lf 15168360 19824461)) (.spT (.lf 15034012 15034012) (.lf 15124094 19750685))) (.lf 19535307 25535474)) (.spT (.spC (.spT (.lf 14970961 14970961) (.lf 15072999 19668906)) (.spT (.lf 14908658 14908658) (.lf 15014802 19596160))) (.lf 19459146 25402192)))) (.spC (.spC (.spT (.spC (.spT (.lf 14847092 14847092) (.lf 14970838 19521428)) (.spT (.lf 14786249 14786249) (.lf 14927403 19463514))) (.lf 19364640 25270306)) (.spT (.spC (.spT (.lf 14726116 14726116) (.lf 14869136 19388612)) (.spT (.lf 14666681 14666681) (.lf 14840320 19330980))) (.lf 19270362 25138317))) (.spC (.spT (.spC (.spT (.lf 14607932 14607932) (.lf 14788306 19255852)) (.spT (.lf 14549858 14549858) (.lf 14744854 19197915))) (.lf 19176415 25006787)) (.spT (.spC (.spT (.lf 14492446 14492446) (.lf 14710395 19122391)) (.spT (.lf 14435685 14435685) (.lf 14653267 19065264))) (.lf 19101653 24885299))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14379565 14379565) (.lf 14611744 18997904)) (.spT (.lf 12349556 16038564) (.lf 14569062 18940994))) (.lf 19028978 24767341)) (.spT (.spC (.spT (.lf 12313423 15986834) (.lf 14526434 18880772)) (.spT (.lf 12277383 15938616) (.lf 14483918 18824084))) (.lf 18954791 24656060))) (.spC (.spT (.spC (.spT (.lf 12238647 15880218) (.lf 14438220 18756582)) (.spT (.lf 12146696 15797292) (.lf 14396085 18693379))) (.lf 18881037 24526972)) (.spT (.spC (.spT (.lf 12113930 15716113) (.lf 14357250 18632429)) (.spT (.lf 12078370 15668481) (.lf 14315106 18576237))) (.lf 18789024 24416556)))) (.spC (.spC (.spT (.spC (.spT (.lf 12046196 15618906) (.lf 14276973 18518916)) (.spT (.lf 12005042 15566103) (.lf 14228198 18456206))) (.lf 18733955 24307065)) (.spT (.spC (.spT (.lf 11950752 15498191) (.lf 14196717 18409628)) (.spT (.lf 11888230 15416896) (.lf 14155287 18347482))) (.lf 18660919 24206639))) (.spC (.spT (.spC (.spT (.lf 11853570 15369028) (.lf 14114018 18291071)) (.spT (.lf 11824687 15328001) (.lf 14079627 18242923))) (.lf 18588379 24106817)) (.spT (.spC (.spT (.lf 11790050 15281055) (.lf 14038385 18187439)) (.spT (.lf 11761280 15233336) (.lf 14004129 18132629))) (.lf 18515839 23998007)))))) = true) :=
  ⟨c4_B4_sub_26, c4_B4_sub_27⟩
