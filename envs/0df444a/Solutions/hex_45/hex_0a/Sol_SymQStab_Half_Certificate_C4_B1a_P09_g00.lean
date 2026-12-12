-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P09_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:33:00.518709+00:00
-- url     : https://prove2.me/submissions/11e0b47b-810f-4ff6-b703-66578819a27d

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_162_p0 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423234978468219089146778996441088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15077730 15077730) (.lf 16292419 16599341)) (.spT (.lf 15069714 15069714) (.lf 16284494 16591416))) (.lf 22091965 22091965)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_162_p1 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234978468219089146778996441088, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15061734 15061734) (.lf 16276539 16583515)) (.spT (.lf 15053788 15053788) (.lf 16268623 16575599))) (.lf 22068572 22068572)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_162_p2 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27706563 27706563) (.lf 30149549 30741220)) (.spT (.lf 27677225 27677225) (.lf 30120092 30711763))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_162_p3 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235133210723999819313358831616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15045876 15045876) (.lf 16260629 16563789)) (.spT (.lf 15038000 15038000) (.lf 16244811 16555880))) (.lf 22045383 22045383)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_162_p4 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235133210723999819313358831616, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15030158 15030158) (.lf 16244780 16547986)) (.spT (.lf 15022350 15022350) (.lf 16236879 16540085))) (.lf 22022397 22022397)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_162_p5 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27648142 27648142) (.lf 30076021 30670821)) (.spT (.lf 27619314 27619314) (.lf 30061321 30641421))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_162_p6 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235287953228910491847721222144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15014577 15014577) (.lf 16228900 16531030)) (.spT (.lf 15006838 15006838) (.lf 16221007 16515243))) (.lf 21999612 21999612)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_162_p7 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235287953228910491847721222144, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14999133 14999133) (.lf 16213083 16507380)) (.spT (.lf 14991463 14991463) (.lf 16197311 16499495))) (.lf 21977027 21977027)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_162_p8 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27590738 27590738) (.lf 30017336 30599927)) (.spT (.lf 27562414 27562414) (.lf 30002664 30570585))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_162_p9 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235442695733821164382083612672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14983826 14983826) (.lf 16197234 16491774)) (.spT (.lf 14976222 14976222) (.lf 16181478 16483896))) (.lf 21954642 21954642)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_162_p10 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235442695733821164382083612672, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14968653 14968653) (.lf 16181448 16473323)) (.spT (.lf 14961117 14961117) (.lf 16173577 16465452))) (.lf 21932454 21932454)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_162_p11 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27534340 27534340) (.lf 29973408 30540445)) (.spT (.lf 27506513 27506513) (.lf 29929480 30496517))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_162 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15077730 15077730) (.lf 16292419 16599341)) (.spT (.lf 15069714 15069714) (.lf 16284494 16591416))) (.lf 22091965 22091965)) (.spT (.spC (.spT (.lf 15061734 15061734) (.lf 16276539 16583515)) (.spT (.lf 15053788 15053788) (.lf 16268623 16575599))) (.lf 22068572 22068572))) (.spC (.spT (.lf 27706563 27706563) (.lf 30149549 30741220)) (.spT (.lf 27677225 27677225) (.lf 30120092 30711763)))) (.spT (.spC (.spT (.spC (.spT (.lf 15045876 15045876) (.lf 16260629 16563789)) (.spT (.lf 15038000 15038000) (.lf 16244811 16555880))) (.lf 22045383 22045383)) (.spT (.spC (.spT (.lf 15030158 15030158) (.lf 16244780 16547986)) (.spT (.lf 15022350 15022350) (.lf 16236879 16540085))) (.lf 22022397 22022397))) (.spC (.spT (.lf 27648142 27648142) (.lf 30076021 30670821)) (.spT (.lf 27619314 27619314) (.lf 30061321 30641421))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15014577 15014577) (.lf 16228900 16531030)) (.spT (.lf 15006838 15006838) (.lf 16221007 16515243))) (.lf 21999612 21999612)) (.spT (.spC (.spT (.lf 14999133 14999133) (.lf 16213083 16507380)) (.spT (.lf 14991463 14991463) (.lf 16197311 16499495))) (.lf 21977027 21977027))) (.spC (.spT (.lf 27590738 27590738) (.lf 30017336 30599927)) (.spT (.lf 27562414 27562414) (.lf 30002664 30570585)))) (.spT (.spC (.spT (.spC (.spT (.lf 14983826 14983826) (.lf 16197234 16491774)) (.spT (.lf 14976222 14976222) (.lf 16181478 16483896))) (.lf 21954642 21954642)) (.spT (.spC (.spT (.lf 14968653 14968653) (.lf 16181448 16473323)) (.spT (.lf 14961117 14961117) (.lf 16173577 16465452))) (.lf 21932454 21932454))) (.spC (.spT (.lf 27534340 27534340) (.lf 29973408 30540445)) (.spT (.lf 27506513 27506513) (.lf 29929480 30496517)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234978468219089146778996441088, 0, true⟩) (by decide +kernel) c4_B1a_sub_162_p0 c4_B1a_sub_162_p1) c4_B1a_sub_162_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235133210723999819313358831616, 0, true⟩) (by decide +kernel) c4_B1a_sub_162_p3 c4_B1a_sub_162_p4) c4_B1a_sub_162_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235287953228910491847721222144, 0, true⟩) (by decide +kernel) c4_B1a_sub_162_p6 c4_B1a_sub_162_p7) c4_B1a_sub_162_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235442695733821164382083612672, 0, true⟩) (by decide +kernel) c4_B1a_sub_162_p9 c4_B1a_sub_162_p10) c4_B1a_sub_162_p11)))

private theorem c4_B1a_sub_163_p0 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235597438238731836916446003200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14953615 14953615) (.lf 16165672 16457821)) (.spT (.lf 14946146 14946146) (.lf 16157809 16449958))) (.lf 21910464 21910464)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_163_p1 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235597438238731836916446003200, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14938710 14938710) (.lf 16149916 16442111)) (.spT (.lf 14931308 14931308) (.lf 16142061 16426401))) (.lf 21888668 21888668)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_163_p2 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27478933 27478933) (.lf 29900387 30467207)) (.spT (.lf 27451599 27451599) (.lf 29900387 30437979))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_163_p3 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235752180743642509450808393728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14923938 14923938) (.lf 16134129 16417383)) (.spT (.lf 14916602 14916602) (.lf 16126282 16409535))) (.lf 21867067 21867067)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_163_p4 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235752180743642509450808393728, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14909298 14909298) (.lf 16118404 16401719)) (.spT (.lf 14902027 14902027) (.lf 16110564 16393879))) (.lf 21845658 21845658)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_163_p5 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27424507 27424507) (.lf 29842044 30396734)) (.spT (.lf 27397658 27397658) (.lf 29842044 30367563))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_163_p6 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235906923248553181985170784256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14894789 14894789) (.lf 16102663 16389947)) (.spT (.lf 14887584 14887584) (.lf 16094827 16374275))) (.lf 21824442 21824442)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_163_p7 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235906923248553181985170784256, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14880411 14880411) (.lf 16086969 16366470)) (.spT (.lf 14873270 14873270) (.lf 16079140 16358642))) (.lf 21803417 21803417)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_163_p8 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27371050 27371050) (.lf 29798338 30340988)) (.spT (.lf 27344681 27344681) (.lf 29783773 30311859))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_163_p9 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236061665753463854519533174784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14866162 14866162) (.lf 16071243 16350977)) (.spT (.lf 14859085 14859085) (.lf 16071243 16343157))) (.lf 21782581 21782581)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_163_p10 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236061665753463854519533174784, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14852041 14852041) (.lf 16063392 16332661)) (.spT (.lf 14845029 14845029) (.lf 16063392 16332661))) (.lf 21761933 21761933)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_163_p11 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27318549 27318549) (.lf 29740195 30282617)) (.spT (.lf 27292655 27292655) (.lf 29740195 30253546))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_163 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14953615 14953615) (.lf 16165672 16457821)) (.spT (.lf 14946146 14946146) (.lf 16157809 16449958))) (.lf 21910464 21910464)) (.spT (.spC (.spT (.lf 14938710 14938710) (.lf 16149916 16442111)) (.spT (.lf 14931308 14931308) (.lf 16142061 16426401))) (.lf 21888668 21888668))) (.spC (.spT (.lf 27478933 27478933) (.lf 29900387 30467207)) (.spT (.lf 27451599 27451599) (.lf 29900387 30437979)))) (.spT (.spC (.spT (.spC (.spT (.lf 14923938 14923938) (.lf 16134129 16417383)) (.spT (.lf 14916602 14916602) (.lf 16126282 16409535))) (.lf 21867067 21867067)) (.spT (.spC (.spT (.lf 14909298 14909298) (.lf 16118404 16401719)) (.spT (.lf 14902027 14902027) (.lf 16110564 16393879))) (.lf 21845658 21845658))) (.spC (.spT (.lf 27424507 27424507) (.lf 29842044 30396734)) (.spT (.lf 27397658 27397658) (.lf 29842044 30367563))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14894789 14894789) (.lf 16102663 16389947)) (.spT (.lf 14887584 14887584) (.lf 16094827 16374275))) (.lf 21824442 21824442)) (.spT (.spC (.spT (.lf 14880411 14880411) (.lf 16086969 16366470)) (.spT (.lf 14873270 14873270) (.lf 16079140 16358642))) (.lf 21803417 21803417))) (.spC (.spT (.lf 27371050 27371050) (.lf 29798338 30340988)) (.spT (.lf 27344681 27344681) (.lf 29783773 30311859)))) (.spT (.spC (.spT (.spC (.spT (.lf 14866162 14866162) (.lf 16071243 16350977)) (.spT (.lf 14859085 14859085) (.lf 16071243 16343157))) (.lf 21782581 21782581)) (.spT (.spC (.spT (.lf 14852041 14852041) (.lf 16063392 16332661)) (.spT (.lf 14845029 14845029) (.lf 16063392 16332661))) (.lf 21761933 21761933))) (.spC (.spT (.lf 27318549 27318549) (.lf 29740195 30282617)) (.spT (.lf 27292655 27292655) (.lf 29740195 30253546)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235597438238731836916446003200, 0, true⟩) (by decide +kernel) c4_B1a_sub_163_p0 c4_B1a_sub_163_p1) c4_B1a_sub_163_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235752180743642509450808393728, 0, true⟩) (by decide +kernel) c4_B1a_sub_163_p3 c4_B1a_sub_163_p4) c4_B1a_sub_163_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235906923248553181985170784256, 0, true⟩) (by decide +kernel) c4_B1a_sub_163_p6 c4_B1a_sub_163_p7) c4_B1a_sub_163_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236061665753463854519533174784, 0, true⟩) (by decide +kernel) c4_B1a_sub_163_p9 c4_B1a_sub_163_p10) c4_B1a_sub_163_p11)))

private theorem c4_B1a_sub_164_p0 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236216408258374527053895565312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14838049 14838049) (.lf 16047932 16317458)) (.spT (.lf 14831101 14831101) (.lf 16040126 16309653))) (.lf 21741473 21741473)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_164_p1 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236216408258374527053895565312, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14824185 14824185) (.lf 16032291 16301862)) (.spT (.lf 14817300 14817300) (.lf 16024493 16294065))) (.lf 21721200 21721200)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_164_p2 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27266995 27266995) (.lf 29711627 30224809)) (.spT (.lf 27241569 27241569) (.lf 29682612 30195794))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_164_p3 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236371150763285199588257955840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14810446 14810446) (.lf 16016642 16285050)) (.spT (.lf 14803624 14803624) (.lf 16008848 16277256))) (.lf 21701111 21701111)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_164_p4 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236371150763285199588257955840, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14796834 14796834) (.lf 16008817 16266796)) (.spT (.lf 14790075 14790075) (.lf 15993244 16266796))) (.lf 21681207 21681207)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_164_p5 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27216375 27216375) (.lf 29639153 30169358)) (.spT (.lf 27191412 27191412) (.lf 29639153 30140385))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_164_p6 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236525893268195872122620346368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14783347 14783347) (.lf 15993187 16257860)) (.spT (.lf 14776650 14776650) (.lf 15985409 16250082))) (.lf 21661486 21661486)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_164_p7 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236525893268195872122620346368, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14769984 14769984) (.lf 15977599 16242318)) (.spT (.lf 14763349 14763349) (.lf 15977599 16234547))) (.lf 21641947 21641947)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_164_p8 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27166679 27166679) (.lf 29595814 30099536)) (.spT (.lf 27142174 27142174) (.lf 29581355 30070619))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_164_p9 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236680635773106544656982736896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14756745 14756745) (.lf 15969771 16226879)) (.spT (.lf 14750172 14750172) (.lf 15962004 16219111))) (.lf 21622589 21622589)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_164_p10 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236680635773106544656982736896, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14743629 14743629) (.lf 15954206 16211367)) (.spT (.lf 14737117 14737117) (.lf 15946446 16203607))) (.lf 21603412 21603412)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_164_p11 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27117897 27117897) (.lf 29538045 30027181)) (.spT (.lf 27093845 27093845) (.lf 29538045 30027181))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_164 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14838049 14838049) (.lf 16047932 16317458)) (.spT (.lf 14831101 14831101) (.lf 16040126 16309653))) (.lf 21741473 21741473)) (.spT (.spC (.spT (.lf 14824185 14824185) (.lf 16032291 16301862)) (.spT (.lf 14817300 14817300) (.lf 16024493 16294065))) (.lf 21721200 21721200))) (.spC (.spT (.lf 27266995 27266995) (.lf 29711627 30224809)) (.spT (.lf 27241569 27241569) (.lf 29682612 30195794)))) (.spT (.spC (.spT (.spC (.spT (.lf 14810446 14810446) (.lf 16016642 16285050)) (.spT (.lf 14803624 14803624) (.lf 16008848 16277256))) (.lf 21701111 21701111)) (.spT (.spC (.spT (.lf 14796834 14796834) (.lf 16008817 16266796)) (.spT (.lf 14790075 14790075) (.lf 15993244 16266796))) (.lf 21681207 21681207))) (.spC (.spT (.lf 27216375 27216375) (.lf 29639153 30169358)) (.spT (.lf 27191412 27191412) (.lf 29639153 30140385))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14783347 14783347) (.lf 15993187 16257860)) (.spT (.lf 14776650 14776650) (.lf 15985409 16250082))) (.lf 21661486 21661486)) (.spT (.spC (.spT (.lf 14769984 14769984) (.lf 15977599 16242318)) (.spT (.lf 14763349 14763349) (.lf 15977599 16234547))) (.lf 21641947 21641947))) (.spC (.spT (.lf 27166679 27166679) (.lf 29595814 30099536)) (.spT (.lf 27142174 27142174) (.lf 29581355 30070619)))) (.spT (.spC (.spT (.spC (.spT (.lf 14756745 14756745) (.lf 15969771 16226879)) (.spT (.lf 14750172 14750172) (.lf 15962004 16219111))) (.lf 21622589 21622589)) (.spT (.spC (.spT (.lf 14743629 14743629) (.lf 15954206 16211367)) (.spT (.lf 14737117 14737117) (.lf 15946446 16203607))) (.lf 21603412 21603412))) (.spC (.spT (.lf 27117897 27117897) (.lf 29538045 30027181)) (.spT (.lf 27093845 27093845) (.lf 29538045 30027181)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236216408258374527053895565312, 0, true⟩) (by decide +kernel) c4_B1a_sub_164_p0 c4_B1a_sub_164_p1) c4_B1a_sub_164_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236371150763285199588257955840, 0, true⟩) (by decide +kernel) c4_B1a_sub_164_p3 c4_B1a_sub_164_p4) c4_B1a_sub_164_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236525893268195872122620346368, 0, true⟩) (by decide +kernel) c4_B1a_sub_164_p6 c4_B1a_sub_164_p7) c4_B1a_sub_164_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236680635773106544656982736896, 0, true⟩) (by decide +kernel) c4_B1a_sub_164_p9 c4_B1a_sub_164_p10) c4_B1a_sub_164_p11)))

private theorem c4_B1a_sub_165_p0 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236835378278017217191345127424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14730636 14730636) (.lf 15938614 16191886)) (.spT (.lf 14724185 14724185) (.lf 15930858 16184130))) (.lf 21584413 21584413)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_165_p1 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236835378278017217191345127424, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14717764 14717764) (.lf 15923079 16176397)) (.spT (.lf 14711373 14711373) (.lf 15915331 16168648))) (.lf 21565592 21565592)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_165_p2 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27070018 27070018) (.lf 29494761 29971966)) (.spT (.lf 27046415 27046415) (.lf 29465930 29943135))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_165_p3 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423236990120782927889725707517952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14705013 14705013) (.lf 15915255 16161054)) (.spT (.lf 14698683 14698683) (.lf 15907514 16153313))) (.lf 21546949 21546949)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_165_p4 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236990120782927889725707517952, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14692383 14692383) (.lf 15899743 16145595)) (.spT (.lf 14686112 14686112) (.lf 15892010 16137862))) (.lf 21528482 21528482)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_165_p5 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27023033 27023033) (.lf 29465986 29943022)) (.spT (.lf 26999873 26999873) (.lf 29437211 29914247))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_165_p6 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237144863287838562260069908480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14679872 14679872) (.lf 15891946 16133962)) (.spT (.lf 14673661 14673661) (.lf 15876487 16126233))) (.lf 21510190 21510190)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_165_p7 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423237144863287838562260069908480, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14667480 14667480) (.lf 15876456 16118518)) (.spT (.lf 14661329 14661329) (.lf 15868734 16110796))) (.lf 21492073 21492073)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_165_p8 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26976932 26976932) (.lf 29422830 29888015)) (.spT (.lf 26954210 26954210) (.lf 29394097 29859282))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_165_p9 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237299605792749234794432299008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14655207 14655207) (.lf 15863945 16099275)) (.spT (.lf 14649115 14649115) (.lf 15863945 16099275))) (.lf 21474129 21474129)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_165_p10 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423237299605792749234794432299008, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14643052 14643052) (.lf 15848483 16083854)) (.spT (.lf 14637018 14637018) (.lf 15848483 16083854))) (.lf 21456357 21456357)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_165_p11 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26931705 26931705) (.lf 29351081 29833130)) (.spT (.lf 26909417 26909417) (.lf 29351081 29804439))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_165 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14730636 14730636) (.lf 15938614 16191886)) (.spT (.lf 14724185 14724185) (.lf 15930858 16184130))) (.lf 21584413 21584413)) (.spT (.spC (.spT (.lf 14717764 14717764) (.lf 15923079 16176397)) (.spT (.lf 14711373 14711373) (.lf 15915331 16168648))) (.lf 21565592 21565592))) (.spC (.spT (.lf 27070018 27070018) (.lf 29494761 29971966)) (.spT (.lf 27046415 27046415) (.lf 29465930 29943135)))) (.spT (.spC (.spT (.spC (.spT (.lf 14705013 14705013) (.lf 15915255 16161054)) (.spT (.lf 14698683 14698683) (.lf 15907514 16153313))) (.lf 21546949 21546949)) (.spT (.spC (.spT (.lf 14692383 14692383) (.lf 15899743 16145595)) (.spT (.lf 14686112 14686112) (.lf 15892010 16137862))) (.lf 21528482 21528482))) (.spC (.spT (.lf 27023033 27023033) (.lf 29465986 29943022)) (.spT (.lf 26999873 26999873) (.lf 29437211 29914247))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14679872 14679872) (.lf 15891946 16133962)) (.spT (.lf 14673661 14673661) (.lf 15876487 16126233))) (.lf 21510190 21510190)) (.spT (.spC (.spT (.lf 14667480 14667480) (.lf 15876456 16118518)) (.spT (.lf 14661329 14661329) (.lf 15868734 16110796))) (.lf 21492073 21492073))) (.spC (.spT (.lf 26976932 26976932) (.lf 29422830 29888015)) (.spT (.lf 26954210 26954210) (.lf 29394097 29859282)))) (.spT (.spC (.spT (.spC (.spT (.lf 14655207 14655207) (.lf 15863945 16099275)) (.spT (.lf 14649115 14649115) (.lf 15863945 16099275))) (.lf 21474129 21474129)) (.spT (.spC (.spT (.lf 14643052 14643052) (.lf 15848483 16083854)) (.spT (.lf 14637018 14637018) (.lf 15848483 16083854))) (.lf 21456357 21456357))) (.spC (.spT (.lf 26931705 26931705) (.lf 29351081 29833130)) (.spT (.lf 26909417 26909417) (.lf 29351081 29804439)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236835378278017217191345127424, 0, true⟩) (by decide +kernel) c4_B1a_sub_165_p0 c4_B1a_sub_165_p1) c4_B1a_sub_165_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236990120782927889725707517952, 0, true⟩) (by decide +kernel) c4_B1a_sub_165_p3 c4_B1a_sub_165_p4) c4_B1a_sub_165_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237144863287838562260069908480, 0, true⟩) (by decide +kernel) c4_B1a_sub_165_p6 c4_B1a_sub_165_p7) c4_B1a_sub_165_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237299605792749234794432299008, 0, true⟩) (by decide +kernel) c4_B1a_sub_165_p9 c4_B1a_sub_165_p10) c4_B1a_sub_165_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15077730 15077730) (.lf 16292419 16599341)) (.spT (.lf 15069714 15069714) (.lf 16284494 16591416))) (.lf 22091965 22091965)) (.spT (.spC (.spT (.lf 15061734 15061734) (.lf 16276539 16583515)) (.spT (.lf 15053788 15053788) (.lf 16268623 16575599))) (.lf 22068572 22068572))) (.spC (.spT (.lf 27706563 27706563) (.lf 30149549 30741220)) (.spT (.lf 27677225 27677225) (.lf 30120092 30711763)))) (.spT (.spC (.spT (.spC (.spT (.lf 15045876 15045876) (.lf 16260629 16563789)) (.spT (.lf 15038000 15038000) (.lf 16244811 16555880))) (.lf 22045383 22045383)) (.spT (.spC (.spT (.lf 15030158 15030158) (.lf 16244780 16547986)) (.spT (.lf 15022350 15022350) (.lf 16236879 16540085))) (.lf 22022397 22022397))) (.spC (.spT (.lf 27648142 27648142) (.lf 30076021 30670821)) (.spT (.lf 27619314 27619314) (.lf 30061321 30641421))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15014577 15014577) (.lf 16228900 16531030)) (.spT (.lf 15006838 15006838) (.lf 16221007 16515243))) (.lf 21999612 21999612)) (.spT (.spC (.spT (.lf 14999133 14999133) (.lf 16213083 16507380)) (.spT (.lf 14991463 14991463) (.lf 16197311 16499495))) (.lf 21977027 21977027))) (.spC (.spT (.lf 27590738 27590738) (.lf 30017336 30599927)) (.spT (.lf 27562414 27562414) (.lf 30002664 30570585)))) (.spT (.spC (.spT (.spC (.spT (.lf 14983826 14983826) (.lf 16197234 16491774)) (.spT (.lf 14976222 14976222) (.lf 16181478 16483896))) (.lf 21954642 21954642)) (.spT (.spC (.spT (.lf 14968653 14968653) (.lf 16181448 16473323)) (.spT (.lf 14961117 14961117) (.lf 16173577 16465452))) (.lf 21932454 21932454))) (.spC (.spT (.lf 27534340 27534340) (.lf 29973408 30540445)) (.spT (.lf 27506513 27506513) (.lf 29929480 30496517)))))) = true) ∧
    (evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14953615 14953615) (.lf 16165672 16457821)) (.spT (.lf 14946146 14946146) (.lf 16157809 16449958))) (.lf 21910464 21910464)) (.spT (.spC (.spT (.lf 14938710 14938710) (.lf 16149916 16442111)) (.spT (.lf 14931308 14931308) (.lf 16142061 16426401))) (.lf 21888668 21888668))) (.spC (.spT (.lf 27478933 27478933) (.lf 29900387 30467207)) (.spT (.lf 27451599 27451599) (.lf 29900387 30437979)))) (.spT (.spC (.spT (.spC (.spT (.lf 14923938 14923938) (.lf 16134129 16417383)) (.spT (.lf 14916602 14916602) (.lf 16126282 16409535))) (.lf 21867067 21867067)) (.spT (.spC (.spT (.lf 14909298 14909298) (.lf 16118404 16401719)) (.spT (.lf 14902027 14902027) (.lf 16110564 16393879))) (.lf 21845658 21845658))) (.spC (.spT (.lf 27424507 27424507) (.lf 29842044 30396734)) (.spT (.lf 27397658 27397658) (.lf 29842044 30367563))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14894789 14894789) (.lf 16102663 16389947)) (.spT (.lf 14887584 14887584) (.lf 16094827 16374275))) (.lf 21824442 21824442)) (.spT (.spC (.spT (.lf 14880411 14880411) (.lf 16086969 16366470)) (.spT (.lf 14873270 14873270) (.lf 16079140 16358642))) (.lf 21803417 21803417))) (.spC (.spT (.lf 27371050 27371050) (.lf 29798338 30340988)) (.spT (.lf 27344681 27344681) (.lf 29783773 30311859)))) (.spT (.spC (.spT (.spC (.spT (.lf 14866162 14866162) (.lf 16071243 16350977)) (.spT (.lf 14859085 14859085) (.lf 16071243 16343157))) (.lf 21782581 21782581)) (.spT (.spC (.spT (.lf 14852041 14852041) (.lf 16063392 16332661)) (.spT (.lf 14845029 14845029) (.lf 16063392 16332661))) (.lf 21761933 21761933))) (.spC (.spT (.lf 27318549 27318549) (.lf 29740195 30282617)) (.spT (.lf 27292655 27292655) (.lf 29740195 30253546)))))) = true) ∧
    (evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14838049 14838049) (.lf 16047932 16317458)) (.spT (.lf 14831101 14831101) (.lf 16040126 16309653))) (.lf 21741473 21741473)) (.spT (.spC (.spT (.lf 14824185 14824185) (.lf 16032291 16301862)) (.spT (.lf 14817300 14817300) (.lf 16024493 16294065))) (.lf 21721200 21721200))) (.spC (.spT (.lf 27266995 27266995) (.lf 29711627 30224809)) (.spT (.lf 27241569 27241569) (.lf 29682612 30195794)))) (.spT (.spC (.spT (.spC (.spT (.lf 14810446 14810446) (.lf 16016642 16285050)) (.spT (.lf 14803624 14803624) (.lf 16008848 16277256))) (.lf 21701111 21701111)) (.spT (.spC (.spT (.lf 14796834 14796834) (.lf 16008817 16266796)) (.spT (.lf 14790075 14790075) (.lf 15993244 16266796))) (.lf 21681207 21681207))) (.spC (.spT (.lf 27216375 27216375) (.lf 29639153 30169358)) (.spT (.lf 27191412 27191412) (.lf 29639153 30140385))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14783347 14783347) (.lf 15993187 16257860)) (.spT (.lf 14776650 14776650) (.lf 15985409 16250082))) (.lf 21661486 21661486)) (.spT (.spC (.spT (.lf 14769984 14769984) (.lf 15977599 16242318)) (.spT (.lf 14763349 14763349) (.lf 15977599 16234547))) (.lf 21641947 21641947))) (.spC (.spT (.lf 27166679 27166679) (.lf 29595814 30099536)) (.spT (.lf 27142174 27142174) (.lf 29581355 30070619)))) (.spT (.spC (.spT (.spC (.spT (.lf 14756745 14756745) (.lf 15969771 16226879)) (.spT (.lf 14750172 14750172) (.lf 15962004 16219111))) (.lf 21622589 21622589)) (.spT (.spC (.spT (.lf 14743629 14743629) (.lf 15954206 16211367)) (.spT (.lf 14737117 14737117) (.lf 15946446 16203607))) (.lf 21603412 21603412))) (.spC (.spT (.lf 27117897 27117897) (.lf 29538045 30027181)) (.spT (.lf 27093845 27093845) (.lf 29538045 30027181)))))) = true) ∧
    (evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14730636 14730636) (.lf 15938614 16191886)) (.spT (.lf 14724185 14724185) (.lf 15930858 16184130))) (.lf 21584413 21584413)) (.spT (.spC (.spT (.lf 14717764 14717764) (.lf 15923079 16176397)) (.spT (.lf 14711373 14711373) (.lf 15915331 16168648))) (.lf 21565592 21565592))) (.spC (.spT (.lf 27070018 27070018) (.lf 29494761 29971966)) (.spT (.lf 27046415 27046415) (.lf 29465930 29943135)))) (.spT (.spC (.spT (.spC (.spT (.lf 14705013 14705013) (.lf 15915255 16161054)) (.spT (.lf 14698683 14698683) (.lf 15907514 16153313))) (.lf 21546949 21546949)) (.spT (.spC (.spT (.lf 14692383 14692383) (.lf 15899743 16145595)) (.spT (.lf 14686112 14686112) (.lf 15892010 16137862))) (.lf 21528482 21528482))) (.spC (.spT (.lf 27023033 27023033) (.lf 29465986 29943022)) (.spT (.lf 26999873 26999873) (.lf 29437211 29914247))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14679872 14679872) (.lf 15891946 16133962)) (.spT (.lf 14673661 14673661) (.lf 15876487 16126233))) (.lf 21510190 21510190)) (.spT (.spC (.spT (.lf 14667480 14667480) (.lf 15876456 16118518)) (.spT (.lf 14661329 14661329) (.lf 15868734 16110796))) (.lf 21492073 21492073))) (.spC (.spT (.lf 26976932 26976932) (.lf 29422830 29888015)) (.spT (.lf 26954210 26954210) (.lf 29394097 29859282)))) (.spT (.spC (.spT (.spC (.spT (.lf 14655207 14655207) (.lf 15863945 16099275)) (.spT (.lf 14649115 14649115) (.lf 15863945 16099275))) (.lf 21474129 21474129)) (.spT (.spC (.spT (.lf 14643052 14643052) (.lf 15848483 16083854)) (.spT (.lf 14637018 14637018) (.lf 15848483 16083854))) (.lf 21456357 21456357))) (.spC (.spT (.lf 26931705 26931705) (.lf 29351081 29833130)) (.spT (.lf 26909417 26909417) (.lf 29351081 29804439)))))) = true) :=
  ⟨c4_B1a_sub_162, c4_B1a_sub_163, c4_B1a_sub_164, c4_B1a_sub_165⟩
