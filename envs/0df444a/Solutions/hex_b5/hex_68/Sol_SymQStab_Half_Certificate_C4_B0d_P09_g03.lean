-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P09_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:19:33.112855+00:00
-- url     : https://prove2.me/submissions/5ad84f29-72e9-4dbe-a3f5-fa1c12c71bb4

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

private theorem c4_B0d_sub_170_p0 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423234978468219089146778996441088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14995805 14995805) (.lf 16268219 16481773)) (.spT (.lf 14987833 14987833) (.lf 16252394 16481773))) (.lf 21971929 21971929)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_170_p1 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234978468219089146778996441088, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14979896 14979896) (.lf 16252363 16465964)) (.spT (.lf 14971993 14971993) (.lf 16236553 16450154))) (.lf 21948663 21948663)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_170_p2 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27556020 27556020) (.lf 30090060 30524386)) (.spT (.lf 27526841 27526841) (.lf 30060646 30494972))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_170_p3 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235133210723999819313358831616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14964125 14964125) (.lf 16223627 16439741)) (.spT (.lf 14956291 14956291) (.lf 16223627 16439741))) (.lf 21925600 21925600)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_170_p4 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235133210723999819313358831616, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14948492 14948492) (.lf 16212723 16426628)) (.spT (.lf 14940727 14940727) (.lf 16212723 16426628))) (.lf 21902738 21902738)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_170_p5 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27497916 27497916) (.lf 30046011 30472441)) (.spT (.lf 27469245 27469245) (.lf 30016669 30428428))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_170_p6 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235287953228910491847721222144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14932996 14932996) (.lf 16196902 16411004)) (.spT (.lf 14925299 14925299) (.lf 16189024 16403126))) (.lf 21880077 21880077)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_170_p7 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235287953228910491847721222144, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14917636 14917636) (.lf 16181115 16395263)) (.spT (.lf 14910007 14910007) (.lf 16173245 16387393))) (.lf 21857615 21857615)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_170_p8 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27440825 27440825) (.lf 29972792 30392056)) (.spT (.lf 27412654 27412654) (.lf 29958150 30362771))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_170_p9 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235442695733821164382083612672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14902411 14902411) (.lf 16160465 16380246)) (.spT (.lf 14894849 14894849) (.lf 16160465 16364449))) (.lf 21835352 21835352)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_170_p10 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235442695733821164382083612672, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14887321 14887321) (.lf 16144714 16364521)) (.spT (.lf 14879826 14879826) (.lf 16144714 16356630))) (.lf 21813285 21813285)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_170_p11 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27384732 27384732) (.lf 29928923 30333415)) (.spT (.lf 27357057 27357057) (.lf 29899695 30304187))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_170 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14995805 14995805) (.lf 16268219 16481773)) (.spT (.lf 14987833 14987833) (.lf 16252394 16481773))) (.lf 21971929 21971929)) (.spT (.spC (.spT (.lf 14979896 14979896) (.lf 16252363 16465964)) (.spT (.lf 14971993 14971993) (.lf 16236553 16450154))) (.lf 21948663 21948663))) (.spC (.spT (.lf 27556020 27556020) (.lf 30090060 30524386)) (.spT (.lf 27526841 27526841) (.lf 30060646 30494972)))) (.spT (.spC (.spT (.spC (.spT (.lf 14964125 14964125) (.lf 16223627 16439741)) (.spT (.lf 14956291 14956291) (.lf 16223627 16439741))) (.lf 21925600 21925600)) (.spT (.spC (.spT (.lf 14948492 14948492) (.lf 16212723 16426628)) (.spT (.lf 14940727 14940727) (.lf 16212723 16426628))) (.lf 21902738 21902738))) (.spC (.spT (.lf 27497916 27497916) (.lf 30046011 30472441)) (.spT (.lf 27469245 27469245) (.lf 30016669 30428428))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14932996 14932996) (.lf 16196902 16411004)) (.spT (.lf 14925299 14925299) (.lf 16189024 16403126))) (.lf 21880077 21880077)) (.spT (.spC (.spT (.lf 14917636 14917636) (.lf 16181115 16395263)) (.spT (.lf 14910007 14910007) (.lf 16173245 16387393))) (.lf 21857615 21857615))) (.spC (.spT (.lf 27440825 27440825) (.lf 29972792 30392056)) (.spT (.lf 27412654 27412654) (.lf 29958150 30362771)))) (.spT (.spC (.spT (.spC (.spT (.lf 14902411 14902411) (.lf 16160465 16380246)) (.spT (.lf 14894849 14894849) (.lf 16160465 16364449))) (.lf 21835352 21835352)) (.spT (.spC (.spT (.lf 14887321 14887321) (.lf 16144714 16364521)) (.spT (.lf 14879826 14879826) (.lf 16144714 16356630))) (.lf 21813285 21813285))) (.spC (.spT (.lf 27384732 27384732) (.lf 29928923 30333415)) (.spT (.lf 27357057 27357057) (.lf 29899695 30304187)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234978468219089146778996441088, 0, true⟩) (by decide +kernel) c4_B0d_sub_170_p0 c4_B0d_sub_170_p1) c4_B0d_sub_170_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235133210723999819313358831616, 0, true⟩) (by decide +kernel) c4_B0d_sub_170_p3 c4_B0d_sub_170_p4) c4_B0d_sub_170_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235287953228910491847721222144, 0, true⟩) (by decide +kernel) c4_B0d_sub_170_p6 c4_B0d_sub_170_p7) c4_B0d_sub_170_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235442695733821164382083612672, 0, true⟩) (by decide +kernel) c4_B0d_sub_170_p9 c4_B0d_sub_170_p10) c4_B0d_sub_170_p11)))

private theorem c4_B0d_sub_171_p0 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235597438238731836916446003200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14872364 14872364) (.lf 16133790 16336456)) (.spT (.lf 14864936 14864936) (.lf 16133790 16336456))) (.lf 21791413 21791413)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_171_p1 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235597438238731836916446003200, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14857541 14857541) (.lf 16118065 16320777)) (.spT (.lf 14850178 14850178) (.lf 16118065 16320777))) (.lf 21769736 21769736)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_171_p2 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27329627 27329627) (.lf 29856003 30263031)) (.spT (.lf 27302441 27302441) (.lf 29841417 30233860))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_171_p3 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235752180743642509450808393728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14842849 14842849) (.lf 16105352 16316945)) (.spT (.lf 14835552 14835552) (.lf 16097480 16301202))) (.lf 21748252 21748252)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_171_p4 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235752180743642509450808393728, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14828289 14828289) (.lf 16089655 16285546)) (.spT (.lf 14821057 14821057) (.lf 16081791 16285546))) (.lf 21726960 21726960)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_171_p5 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27275497 27275497) (.lf 29812290 30207314)) (.spT (.lf 27248793 27248793) (.lf 29768598 30163623))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_171_p6 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235906923248553181985170784256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14813858 14813858) (.lf 16078734 16277757)) (.spT (.lf 14806692 14806692) (.lf 16063093 16269937))) (.lf 21705859 21705859)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_171_p7 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235906923248553181985170784256, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14799558 14799558) (.lf 16063062 16254311)) (.spT (.lf 14792456 14792456) (.lf 16047437 16254311))) (.lf 21684948 21684948)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_171_p8 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27222330 27222330) (.lf 29754119 30134452)) (.spT (.lf 27196104 27196104) (.lf 29739584 30119916))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_171_p9 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236061665753463854519533174784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14785386 14785386) (.lf 16042563 16242719)) (.spT (.lf 14778349 14778349) (.lf 16042563 16234878))) (.lf 21664225 21664225)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_171_p10 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236061665753463854519533174784, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14771343 14771343) (.lf 16026927 16227108)) (.spT (.lf 14764369 14764369) (.lf 16026927 16219275))) (.lf 21643690 21643690)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_171_p11 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27170114 27170114) (.lf 29696062 30078935)) (.spT (.lf 27144360 27144360) (.lf 29681555 30049920))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_171 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14872364 14872364) (.lf 16133790 16336456)) (.spT (.lf 14864936 14864936) (.lf 16133790 16336456))) (.lf 21791413 21791413)) (.spT (.spC (.spT (.lf 14857541 14857541) (.lf 16118065 16320777)) (.spT (.lf 14850178 14850178) (.lf 16118065 16320777))) (.lf 21769736 21769736))) (.spC (.spT (.lf 27329627 27329627) (.lf 29856003 30263031)) (.spT (.lf 27302441 27302441) (.lf 29841417 30233860)))) (.spT (.spC (.spT (.spC (.spT (.lf 14842849 14842849) (.lf 16105352 16316945)) (.spT (.lf 14835552 14835552) (.lf 16097480 16301202))) (.lf 21748252 21748252)) (.spT (.spC (.spT (.lf 14828289 14828289) (.lf 16089655 16285546)) (.spT (.lf 14821057 14821057) (.lf 16081791 16285546))) (.lf 21726960 21726960))) (.spC (.spT (.lf 27275497 27275497) (.lf 29812290 30207314)) (.spT (.lf 27248793 27248793) (.lf 29768598 30163623))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14813858 14813858) (.lf 16078734 16277757)) (.spT (.lf 14806692 14806692) (.lf 16063093 16269937))) (.lf 21705859 21705859)) (.spT (.spC (.spT (.lf 14799558 14799558) (.lf 16063062 16254311)) (.spT (.lf 14792456 14792456) (.lf 16047437 16254311))) (.lf 21684948 21684948))) (.spC (.spT (.lf 27222330 27222330) (.lf 29754119 30134452)) (.spT (.lf 27196104 27196104) (.lf 29739584 30119916)))) (.spT (.spC (.spT (.spC (.spT (.lf 14785386 14785386) (.lf 16042563 16242719)) (.spT (.lf 14778349 14778349) (.lf 16042563 16234878))) (.lf 21664225 21664225)) (.spT (.spC (.spT (.lf 14771343 14771343) (.lf 16026927 16227108)) (.spT (.lf 14764369 14764369) (.lf 16026927 16219275))) (.lf 21643690 21643690))) (.spC (.spT (.lf 27170114 27170114) (.lf 29696062 30078935)) (.spT (.lf 27144360 27144360) (.lf 29681555 30049920)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235597438238731836916446003200, 0, true⟩) (by decide +kernel) c4_B0d_sub_171_p0 c4_B0d_sub_171_p1) c4_B0d_sub_171_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235752180743642509450808393728, 0, true⟩) (by decide +kernel) c4_B0d_sub_171_p3 c4_B0d_sub_171_p4) c4_B0d_sub_171_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235906923248553181985170784256, 0, true⟩) (by decide +kernel) c4_B0d_sub_171_p6 c4_B0d_sub_171_p7) c4_B0d_sub_171_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236061665753463854519533174784, 0, true⟩) (by decide +kernel) c4_B0d_sub_171_p9 c4_B0d_sub_171_p10) c4_B0d_sub_171_p11)))

private theorem c4_B0d_sub_172_p0 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236216408258374527053895565312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14757427 14757427) (.lf 16011215 16211536)) (.spT (.lf 14750516 14750516) (.lf 16011215 16203710))) (.lf 21623341 21623341)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_172_p1 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236216408258374527053895565312, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14743637 14743637) (.lf 15995610 16195956)) (.spT (.lf 14736790 14736790) (.lf 15995610 16180320))) (.lf 21603178 21603178)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_172_p2 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27118840 27118840) (.lf 29638035 30020715)) (.spT (.lf 27093552 27093552) (.lf 29623556 29991758))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_172_p3 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236371150763285199588257955840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14729974 14729974) (.lf 15992565 16178996)) (.spT (.lf 14723189 14723189) (.lf 15977008 16171217))) (.lf 21583198 21583198)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_172_p4 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236371150763285199588257955840, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14716436 14716436) (.lf 15976978 16163454)) (.spT (.lf 14709713 14709713) (.lf 15961436 16155683))) (.lf 21563402 21563402)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_172_p5 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27068495 27068495) (.lf 29594662 29965433)) (.spT (.lf 27043668 27043668) (.lf 29565747 29936518))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_172_p6 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236525893268195872122620346368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14703022 14703022) (.lf 15961341 16147993)) (.spT (.lf 14696361 14696361) (.lf 15945815 16140229))) (.lf 21543788 21543788)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_172_p7 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236525893268195872122620346368, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14689732 14689732) (.lf 15945784 16132481)) (.spT (.lf 14683133 14683133) (.lf 15938029 16124726))) (.lf 21524356 21524356)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_172_p8 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27019069 27019069) (.lf 29536881 29907513)) (.spT (.lf 26994698 26994698) (.lf 29522452 29878654))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_172_p9 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236680635773106544656982736896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14676565 14676565) (.lf 15933218 16122263)) (.spT (.lf 14670027 14670027) (.lf 15917643 16106688))) (.lf 21505103 21505103)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_172_p10 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236680635773106544656982736896, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14663520 14663520) (.lf 15917689 16106759)) (.spT (.lf 14657043 14657043) (.lf 15909909 16091199))) (.lf 21486030 21486030)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_172_p11 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26970552 26970552) (.lf 29479248 29856647)) (.spT (.lf 26946631 26946631) (.lf 29479248 29827830))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_172 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14757427 14757427) (.lf 16011215 16211536)) (.spT (.lf 14750516 14750516) (.lf 16011215 16203710))) (.lf 21623341 21623341)) (.spT (.spC (.spT (.lf 14743637 14743637) (.lf 15995610 16195956)) (.spT (.lf 14736790 14736790) (.lf 15995610 16180320))) (.lf 21603178 21603178))) (.spC (.spT (.lf 27118840 27118840) (.lf 29638035 30020715)) (.spT (.lf 27093552 27093552) (.lf 29623556 29991758)))) (.spT (.spC (.spT (.spC (.spT (.lf 14729974 14729974) (.lf 15992565 16178996)) (.spT (.lf 14723189 14723189) (.lf 15977008 16171217))) (.lf 21583198 21583198)) (.spT (.spC (.spT (.lf 14716436 14716436) (.lf 15976978 16163454)) (.spT (.lf 14709713 14709713) (.lf 15961436 16155683))) (.lf 21563402 21563402))) (.spC (.spT (.lf 27068495 27068495) (.lf 29594662 29965433)) (.spT (.lf 27043668 27043668) (.lf 29565747 29936518))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14703022 14703022) (.lf 15961341 16147993)) (.spT (.lf 14696361 14696361) (.lf 15945815 16140229))) (.lf 21543788 21543788)) (.spT (.spC (.spT (.lf 14689732 14689732) (.lf 15945784 16132481)) (.spT (.lf 14683133 14683133) (.lf 15938029 16124726))) (.lf 21524356 21524356))) (.spC (.spT (.lf 27019069 27019069) (.lf 29536881 29907513)) (.spT (.lf 26994698 26994698) (.lf 29522452 29878654)))) (.spT (.spC (.spT (.spC (.spT (.lf 14676565 14676565) (.lf 15933218 16122263)) (.spT (.lf 14670027 14670027) (.lf 15917643 16106688))) (.lf 21505103 21505103)) (.spT (.spC (.spT (.lf 14663520 14663520) (.lf 15917689 16106759)) (.spT (.lf 14657043 14657043) (.lf 15909909 16091199))) (.lf 21486030 21486030))) (.spC (.spT (.lf 26970552 26970552) (.lf 29479248 29856647)) (.spT (.lf 26946631 26946631) (.lf 29479248 29827830)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236216408258374527053895565312, 0, true⟩) (by decide +kernel) c4_B0d_sub_172_p0 c4_B0d_sub_172_p1) c4_B0d_sub_172_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236371150763285199588257955840, 0, true⟩) (by decide +kernel) c4_B0d_sub_172_p3 c4_B0d_sub_172_p4) c4_B0d_sub_172_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236525893268195872122620346368, 0, true⟩) (by decide +kernel) c4_B0d_sub_172_p6 c4_B0d_sub_172_p7) c4_B0d_sub_172_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236680635773106544656982736896, 0, true⟩) (by decide +kernel) c4_B0d_sub_172_p9 c4_B0d_sub_172_p10) c4_B0d_sub_172_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14995805 14995805) (.lf 16268219 16481773)) (.spT (.lf 14987833 14987833) (.lf 16252394 16481773))) (.lf 21971929 21971929)) (.spT (.spC (.spT (.lf 14979896 14979896) (.lf 16252363 16465964)) (.spT (.lf 14971993 14971993) (.lf 16236553 16450154))) (.lf 21948663 21948663))) (.spC (.spT (.lf 27556020 27556020) (.lf 30090060 30524386)) (.spT (.lf 27526841 27526841) (.lf 30060646 30494972)))) (.spT (.spC (.spT (.spC (.spT (.lf 14964125 14964125) (.lf 16223627 16439741)) (.spT (.lf 14956291 14956291) (.lf 16223627 16439741))) (.lf 21925600 21925600)) (.spT (.spC (.spT (.lf 14948492 14948492) (.lf 16212723 16426628)) (.spT (.lf 14940727 14940727) (.lf 16212723 16426628))) (.lf 21902738 21902738))) (.spC (.spT (.lf 27497916 27497916) (.lf 30046011 30472441)) (.spT (.lf 27469245 27469245) (.lf 30016669 30428428))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14932996 14932996) (.lf 16196902 16411004)) (.spT (.lf 14925299 14925299) (.lf 16189024 16403126))) (.lf 21880077 21880077)) (.spT (.spC (.spT (.lf 14917636 14917636) (.lf 16181115 16395263)) (.spT (.lf 14910007 14910007) (.lf 16173245 16387393))) (.lf 21857615 21857615))) (.spC (.spT (.lf 27440825 27440825) (.lf 29972792 30392056)) (.spT (.lf 27412654 27412654) (.lf 29958150 30362771)))) (.spT (.spC (.spT (.spC (.spT (.lf 14902411 14902411) (.lf 16160465 16380246)) (.spT (.lf 14894849 14894849) (.lf 16160465 16364449))) (.lf 21835352 21835352)) (.spT (.spC (.spT (.lf 14887321 14887321) (.lf 16144714 16364521)) (.spT (.lf 14879826 14879826) (.lf 16144714 16356630))) (.lf 21813285 21813285))) (.spC (.spT (.lf 27384732 27384732) (.lf 29928923 30333415)) (.spT (.lf 27357057 27357057) (.lf 29899695 30304187)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14872364 14872364) (.lf 16133790 16336456)) (.spT (.lf 14864936 14864936) (.lf 16133790 16336456))) (.lf 21791413 21791413)) (.spT (.spC (.spT (.lf 14857541 14857541) (.lf 16118065 16320777)) (.spT (.lf 14850178 14850178) (.lf 16118065 16320777))) (.lf 21769736 21769736))) (.spC (.spT (.lf 27329627 27329627) (.lf 29856003 30263031)) (.spT (.lf 27302441 27302441) (.lf 29841417 30233860)))) (.spT (.spC (.spT (.spC (.spT (.lf 14842849 14842849) (.lf 16105352 16316945)) (.spT (.lf 14835552 14835552) (.lf 16097480 16301202))) (.lf 21748252 21748252)) (.spT (.spC (.spT (.lf 14828289 14828289) (.lf 16089655 16285546)) (.spT (.lf 14821057 14821057) (.lf 16081791 16285546))) (.lf 21726960 21726960))) (.spC (.spT (.lf 27275497 27275497) (.lf 29812290 30207314)) (.spT (.lf 27248793 27248793) (.lf 29768598 30163623))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14813858 14813858) (.lf 16078734 16277757)) (.spT (.lf 14806692 14806692) (.lf 16063093 16269937))) (.lf 21705859 21705859)) (.spT (.spC (.spT (.lf 14799558 14799558) (.lf 16063062 16254311)) (.spT (.lf 14792456 14792456) (.lf 16047437 16254311))) (.lf 21684948 21684948))) (.spC (.spT (.lf 27222330 27222330) (.lf 29754119 30134452)) (.spT (.lf 27196104 27196104) (.lf 29739584 30119916)))) (.spT (.spC (.spT (.spC (.spT (.lf 14785386 14785386) (.lf 16042563 16242719)) (.spT (.lf 14778349 14778349) (.lf 16042563 16234878))) (.lf 21664225 21664225)) (.spT (.spC (.spT (.lf 14771343 14771343) (.lf 16026927 16227108)) (.spT (.lf 14764369 14764369) (.lf 16026927 16219275))) (.lf 21643690 21643690))) (.spC (.spT (.lf 27170114 27170114) (.lf 29696062 30078935)) (.spT (.lf 27144360 27144360) (.lf 29681555 30049920)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14757427 14757427) (.lf 16011215 16211536)) (.spT (.lf 14750516 14750516) (.lf 16011215 16203710))) (.lf 21623341 21623341)) (.spT (.spC (.spT (.lf 14743637 14743637) (.lf 15995610 16195956)) (.spT (.lf 14736790 14736790) (.lf 15995610 16180320))) (.lf 21603178 21603178))) (.spC (.spT (.lf 27118840 27118840) (.lf 29638035 30020715)) (.spT (.lf 27093552 27093552) (.lf 29623556 29991758)))) (.spT (.spC (.spT (.spC (.spT (.lf 14729974 14729974) (.lf 15992565 16178996)) (.spT (.lf 14723189 14723189) (.lf 15977008 16171217))) (.lf 21583198 21583198)) (.spT (.spC (.spT (.lf 14716436 14716436) (.lf 15976978 16163454)) (.spT (.lf 14709713 14709713) (.lf 15961436 16155683))) (.lf 21563402 21563402))) (.spC (.spT (.lf 27068495 27068495) (.lf 29594662 29965433)) (.spT (.lf 27043668 27043668) (.lf 29565747 29936518))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14703022 14703022) (.lf 15961341 16147993)) (.spT (.lf 14696361 14696361) (.lf 15945815 16140229))) (.lf 21543788 21543788)) (.spT (.spC (.spT (.lf 14689732 14689732) (.lf 15945784 16132481)) (.spT (.lf 14683133 14683133) (.lf 15938029 16124726))) (.lf 21524356 21524356))) (.spC (.spT (.lf 27019069 27019069) (.lf 29536881 29907513)) (.spT (.lf 26994698 26994698) (.lf 29522452 29878654)))) (.spT (.spC (.spT (.spC (.spT (.lf 14676565 14676565) (.lf 15933218 16122263)) (.spT (.lf 14670027 14670027) (.lf 15917643 16106688))) (.lf 21505103 21505103)) (.spT (.spC (.spT (.lf 14663520 14663520) (.lf 15917689 16106759)) (.spT (.lf 14657043 14657043) (.lf 15909909 16091199))) (.lf 21486030 21486030))) (.spC (.spT (.lf 26970552 26970552) (.lf 29479248 29856647)) (.spT (.lf 26946631 26946631) (.lf 29479248 29827830)))))) = true) :=
  ⟨c4_B0d_sub_170, c4_B0d_sub_171, c4_B0d_sub_172⟩
