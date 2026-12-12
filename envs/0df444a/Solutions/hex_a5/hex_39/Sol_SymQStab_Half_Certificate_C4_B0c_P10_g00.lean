-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P10_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:18:14.823984+00:00
-- url     : https://prove2.me/submissions/e3650bca-268b-4c7c-a5e0-0df1e480cc1d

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_154_p0 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 712356696 776918308) (.lf 712356696 776918308)) (.spC (.lf 857281794 948681387) (.lf 857281794 948681387))) (.spT (.spC (.lf 734180052 793678354) (.lf 734180052 793678354)) (.lf 884497089 968520801))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_154_p1 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 999954778 1123334454) (.lf 1137735603 1296604280)) (.spT (.lf 1032723902 1143880717) (.lf 1175019888 1318516701))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_154 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 712356696 776918308) (.lf 712356696 776918308)) (.spC (.lf 857281794 948681387) (.lf 857281794 948681387))) (.spT (.spC (.lf 734180052 793678354) (.lf 734180052 793678354)) (.lf 884497089 968520801))) (.spC (.spT (.lf 999954778 1123334454) (.lf 1137735603 1296604280)) (.spT (.lf 1032723902 1143880717) (.lf 1175019888 1318516701)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0c_sub_154_p0 c4_B0c_sub_154_p1)

private theorem c4_B0c_sub_155_p0 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.spT (.lf 1271900857 1469606089) (.lf 1337193509 1555792389)) (.lf 1358418803 1569058198)) (.spC (.lf 1587055582 1898957316) (.lf 1613847980 1911565503))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_155_p1 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1848410142 2245728647) (.lf 1848410142 2245728647)) (.spC (.lf 2070832940 2575527967) (.lf 2103189704 2587661754))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_155 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.spT (.lf 1271900857 1469606089) (.lf 1337193509 1555792389)) (.lf 1358418803 1569058198)) (.spC (.lf 1587055582 1898957316) (.lf 1613847980 1911565503))) (.spT (.spC (.lf 1848410142 2245728647) (.lf 1848410142 2245728647)) (.spC (.lf 2070832940 2575527967) (.lf 2103189704 2587661754)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0c_sub_155_p0 c4_B0c_sub_155_p1)

theorem c4_B0c_bot_s1_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0c_sub_157_p0 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227550827983376865129601695744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15392397 15392397) (.lf 16582530 16858747)) (.spT (.lf 15378606 15378606) (.lf 16574441 16850658))) (.lf 22087921 22087921)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_157_p1 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227550827983376865129601695744, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15364880 15364880) (.lf 16558204 16834488)) (.spT (.lf 15351218 15351218) (.lf 16550127 16818333))) (.lf 22067658 22067658)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_157_p2 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27449864 27449864) (.lf 29850863 30374688)) (.spT (.lf 27435352 27435352) (.lf 29836288 30360112))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_157_p3 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227705570488287537663964086272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15337620 15337620) (.lf 16533227 16807972)) (.spT (.lf 15324086 15324086) (.lf 16525158 16791835))) (.lf 22047685 22047685)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_157_p4 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227705570488287537663964086272, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15310615 15310615) (.lf 16509020 16778594)) (.spT (.lf 15297207 15297207) (.lf 16492890 16770529))) (.lf 22027999 22027999)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_157_p5 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27421157 27421157) (.lf 29821726 30348046)) (.spT (.lf 27407276 27407276) (.lf 29821726 30333484))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_157_p6 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227860312993198210198326476800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15283861 15283861) (.lf 16483972 16750916)) (.spT (.lf 15270578 15270578) (.lf 16467874 16742867))) (.lf 22008597 22008597)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_157_p7 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227860312993198210198326476800, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15257357 15257357) (.lf 16454624 16728348)) (.spT (.lf 15244197 15244197) (.lf 16446597 16712295))) (.lf 21989477 21989477)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_157_p8 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27393705 27393705) (.lf 29811362 30322974)) (.spT (.lf 27380443 27380443) (.lf 29796799 30308411))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_157_p9 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228015055498108882732688867328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15231099 15231099) (.lf 16438551 16704447)) (.spT (.lf 15218061 15218061) (.lf 16422513 16688409))) (.lf 21970635 21970635)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_157_p10 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228015055498108882732688867328, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15205085 15205085) (.lf 16414495 16680457)) (.spT (.lf 15192169 15192169) (.lf 16398480 16664442))) (.lf 21952070 21952070)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_157_p11 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27367485 27367485) (.lf 29796799 30308271)) (.spT (.lf 27354830 27354830) (.lf 29782256 30293729))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_157 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15392397 15392397) (.lf 16582530 16858747)) (.spT (.lf 15378606 15378606) (.lf 16574441 16850658))) (.lf 22087921 22087921)) (.spT (.spC (.spT (.lf 15364880 15364880) (.lf 16558204 16834488)) (.spT (.lf 15351218 15351218) (.lf 16550127 16818333))) (.lf 22067658 22067658))) (.spC (.spT (.lf 27449864 27449864) (.lf 29850863 30374688)) (.spT (.lf 27435352 27435352) (.lf 29836288 30360112)))) (.spT (.spC (.spT (.spC (.spT (.lf 15337620 15337620) (.lf 16533227 16807972)) (.spT (.lf 15324086 15324086) (.lf 16525158 16791835))) (.lf 22047685 22047685)) (.spT (.spC (.spT (.lf 15310615 15310615) (.lf 16509020 16778594)) (.spT (.lf 15297207 15297207) (.lf 16492890 16770529))) (.lf 22027999 22027999))) (.spC (.spT (.lf 27421157 27421157) (.lf 29821726 30348046)) (.spT (.lf 27407276 27407276) (.lf 29821726 30333484))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15283861 15283861) (.lf 16483972 16750916)) (.spT (.lf 15270578 15270578) (.lf 16467874 16742867))) (.lf 22008597 22008597)) (.spT (.spC (.spT (.lf 15257357 15257357) (.lf 16454624 16728348)) (.spT (.lf 15244197 15244197) (.lf 16446597 16712295))) (.lf 21989477 21989477))) (.spC (.spT (.lf 27393705 27393705) (.lf 29811362 30322974)) (.spT (.lf 27380443 27380443) (.lf 29796799 30308411)))) (.spT (.spC (.spT (.spC (.spT (.lf 15231099 15231099) (.lf 16438551 16704447)) (.spT (.lf 15218061 15218061) (.lf 16422513 16688409))) (.lf 21970635 21970635)) (.spT (.spC (.spT (.lf 15205085 15205085) (.lf 16414495 16680457)) (.spT (.lf 15192169 15192169) (.lf 16398480 16664442))) (.lf 21952070 21952070))) (.spC (.spT (.lf 27367485 27367485) (.lf 29796799 30308271)) (.spT (.lf 27354830 27354830) (.lf 29782256 30293729)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227550827983376865129601695744, 0, true⟩) (by decide +kernel) c4_B0c_sub_157_p0 c4_B0c_sub_157_p1) c4_B0c_sub_157_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227705570488287537663964086272, 0, true⟩) (by decide +kernel) c4_B0c_sub_157_p3 c4_B0c_sub_157_p4) c4_B0c_sub_157_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227860312993198210198326476800, 0, true⟩) (by decide +kernel) c4_B0c_sub_157_p6 c4_B0c_sub_157_p7) c4_B0c_sub_157_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228015055498108882732688867328, 0, true⟩) (by decide +kernel) c4_B0c_sub_157_p9 c4_B0c_sub_157_p10) c4_B0c_sub_157_p11)))

private theorem c4_B0c_sub_158_p0 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228169798003019555267051257856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15179313 15179313) (.lf 16390473 16653986)) (.spT (.lf 15166517 15166517) (.lf 16374475 16637987))) (.lf 21933779 21933779)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_158_p1 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228169798003019555267051257856, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15153780 15153780) (.lf 16366468 16630024)) (.spT (.lf 15141103 15141103) (.lf 16358476 16614042))) (.lf 21915759 21915759)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_158_p2 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27342476 27342476) (.lf 29782242 30281712)) (.spT (.lf 27330418 27330418) (.lf 29767714 30267184))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_158_p3 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228324540507930227801413648384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15128485 15128485) (.lf 16342509 16600977)) (.spT (.lf 15115925 15115925) (.lf 16326542 16592994))) (.lf 21898007 21898007)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_158_p4 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228324540507930227801413648384, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15103424 15103424) (.lf 16321278 16582328)) (.spT (.lf 15090980 15090980) (.lf 16313317 16566405))) (.lf 21880523 21880523)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_158_p5 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27318655 27318655) (.lf 29767686 30267063)) (.spT (.lf 27307185 27307185) (.lf 29753172 30252549))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_158_p6 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228479283012840900335776038912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15078595 15078595) (.lf 16295241 16555156)) (.spT (.lf 15066267 15066267) (.lf 16287288 16547203))) (.lf 21863302 21863302)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_158_p7 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228479283012840900335776038912, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15053996 15053996) (.lf 16271444 16531432)) (.spT (.lf 15041783 15041783) (.lf 16263507 16515557))) (.lf 21846343 21846343)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_158_p8 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27296005 27296005) (.lf 29761216 30248585)) (.spT (.lf 27285111 27285111) (.lf 29746670 30234039))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_158_p9 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228634025517751572870138429440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15029626 15029626) (.lf 16255539 16507751)) (.spT (.lf 15017525 15017525) (.lf 16247606 16499817))) (.lf 21829643 21829643)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_158_p10 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228634025517751572870138429440, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15005481 15005481) (.lf 16226426 16476136)) (.spT (.lf 14993492 14993492) (.lf 16226426 16476136))) (.lf 21813201 21813201)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_158_p11 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27274503 27274503) (.lf 29732166 30219397)) (.spT (.lf 27264178 27264178) (.lf 29732166 30219397))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_158 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15179313 15179313) (.lf 16390473 16653986)) (.spT (.lf 15166517 15166517) (.lf 16374475 16637987))) (.lf 21933779 21933779)) (.spT (.spC (.spT (.lf 15153780 15153780) (.lf 16366468 16630024)) (.spT (.lf 15141103 15141103) (.lf 16358476 16614042))) (.lf 21915759 21915759))) (.spC (.spT (.lf 27342476 27342476) (.lf 29782242 30281712)) (.spT (.lf 27330418 27330418) (.lf 29767714 30267184)))) (.spT (.spC (.spT (.spC (.spT (.lf 15128485 15128485) (.lf 16342509 16600977)) (.spT (.lf 15115925 15115925) (.lf 16326542 16592994))) (.lf 21898007 21898007)) (.spT (.spC (.spT (.lf 15103424 15103424) (.lf 16321278 16582328)) (.spT (.lf 15090980 15090980) (.lf 16313317 16566405))) (.lf 21880523 21880523))) (.spC (.spT (.lf 27318655 27318655) (.lf 29767686 30267063)) (.spT (.lf 27307185 27307185) (.lf 29753172 30252549))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15078595 15078595) (.lf 16295241 16555156)) (.spT (.lf 15066267 15066267) (.lf 16287288 16547203))) (.lf 21863302 21863302)) (.spT (.spC (.spT (.lf 15053996 15053996) (.lf 16271444 16531432)) (.spT (.lf 15041783 15041783) (.lf 16263507 16515557))) (.lf 21846343 21846343))) (.spC (.spT (.lf 27296005 27296005) (.lf 29761216 30248585)) (.spT (.lf 27285111 27285111) (.lf 29746670 30234039)))) (.spT (.spC (.spT (.spC (.spT (.lf 15029626 15029626) (.lf 16255539 16507751)) (.spT (.lf 15017525 15017525) (.lf 16247606 16499817))) (.lf 21829643 21829643)) (.spT (.spC (.spT (.lf 15005481 15005481) (.lf 16226426 16476136)) (.spT (.lf 14993492 14993492) (.lf 16226426 16476136))) (.lf 21813201 21813201))) (.spC (.spT (.lf 27274503 27274503) (.lf 29732166 30219397)) (.spT (.lf 27264178 27264178) (.lf 29732166 30219397)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228169798003019555267051257856, 0, true⟩) (by decide +kernel) c4_B0c_sub_158_p0 c4_B0c_sub_158_p1) c4_B0c_sub_158_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228324540507930227801413648384, 0, true⟩) (by decide +kernel) c4_B0c_sub_158_p3 c4_B0c_sub_158_p4) c4_B0c_sub_158_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228479283012840900335776038912, 0, true⟩) (by decide +kernel) c4_B0c_sub_158_p6 c4_B0c_sub_158_p7) c4_B0c_sub_158_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228634025517751572870138429440, 0, true⟩) (by decide +kernel) c4_B0c_sub_158_p9 c4_B0c_sub_158_p10) c4_B0c_sub_158_p11)))

private theorem c4_B0c_sub_159_p0 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228788768022662245404500819968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14981559 14981559) (.lf 16210598 16460424)) (.spT (.lf 14969682 14969682) (.lf 16194799 16444624))) (.lf 21797013 21797013)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_159_p1 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228788768022662245404500819968, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14957859 14957859) (.lf 16186891 16435429)) (.spT (.lf 14946091 14946091) (.lf 16178999 16419645))) (.lf 21781078 21781078)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_159_p2 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27254133 27254133) (.lf 29717676 30204790)) (.spT (.lf 27244366 27244366) (.lf 29717676 30204790))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_159_p3 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423228943510527572917938863210496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14934378 14934378) (.lf 16163207 16415642)) (.spT (.lf 14922719 14922719) (.lf 16163207 16399873))) (.lf 21765393 21765393)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_159_p4 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228943510527572917938863210496, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14911115 14911115) (.lf 16155311 16398546)) (.spT (.lf 14899564 14899564) (.lf 16139549 16382784))) (.lf 21749957 21749957)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_159_p5 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27234874 27234874) (.lf 29717676 30192882)) (.spT (.lf 27225657 27225657) (.lf 29703173 30178378))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_159_p6 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229098253032483590473225601024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14888066 14888066) (.lf 16131646 16375041)) (.spT (.lf 14876622 14876622) (.lf 16115907 16359303))) (.lf 21734767 21734767)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_159_p7 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229098253032483590473225601024, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14865231 14865231) (.lf 16108008 16351444)) (.spT (.lf 14853892 14853892) (.lf 16092285 16335721))) (.lf 21719821 21719821)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_159_p8 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27216710 27216710) (.lf 29703144 30178263)) (.spT (.lf 27208033 27208033) (.lf 29703144 30178263))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_159_p9 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229252995537394263007587991552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14842607 14842607) (.lf 16084446 16324008)) (.spT (.lf 14831373 14831373) (.lf 16076589 16324008))) (.lf 21705117 21705117)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_159_p10 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229252995537394263007587991552, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14820192 14820192) (.lf 16060858 16308304)) (.spT (.lf 14809062 14809062) (.lf 16060858 16292604))) (.lf 21690653 21690653)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_159_p11 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27199624 27199624) (.lf 29696350 30159531)) (.spT (.lf 27191479 27191479) (.lf 29681828 30159531))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_159 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14981559 14981559) (.lf 16210598 16460424)) (.spT (.lf 14969682 14969682) (.lf 16194799 16444624))) (.lf 21797013 21797013)) (.spT (.spC (.spT (.lf 14957859 14957859) (.lf 16186891 16435429)) (.spT (.lf 14946091 14946091) (.lf 16178999 16419645))) (.lf 21781078 21781078))) (.spC (.spT (.lf 27254133 27254133) (.lf 29717676 30204790)) (.spT (.lf 27244366 27244366) (.lf 29717676 30204790)))) (.spT (.spC (.spT (.spC (.spT (.lf 14934378 14934378) (.lf 16163207 16415642)) (.spT (.lf 14922719 14922719) (.lf 16163207 16399873))) (.lf 21765393 21765393)) (.spT (.spC (.spT (.lf 14911115 14911115) (.lf 16155311 16398546)) (.spT (.lf 14899564 14899564) (.lf 16139549 16382784))) (.lf 21749957 21749957))) (.spC (.spT (.lf 27234874 27234874) (.lf 29717676 30192882)) (.spT (.lf 27225657 27225657) (.lf 29703173 30178378))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14888066 14888066) (.lf 16131646 16375041)) (.spT (.lf 14876622 14876622) (.lf 16115907 16359303))) (.lf 21734767 21734767)) (.spT (.spC (.spT (.lf 14865231 14865231) (.lf 16108008 16351444)) (.spT (.lf 14853892 14853892) (.lf 16092285 16335721))) (.lf 21719821 21719821))) (.spC (.spT (.lf 27216710 27216710) (.lf 29703144 30178263)) (.spT (.lf 27208033 27208033) (.lf 29703144 30178263)))) (.spT (.spC (.spT (.spC (.spT (.lf 14842607 14842607) (.lf 16084446 16324008)) (.spT (.lf 14831373 14831373) (.lf 16076589 16324008))) (.lf 21705117 21705117)) (.spT (.spC (.spT (.lf 14820192 14820192) (.lf 16060858 16308304)) (.spT (.lf 14809062 14809062) (.lf 16060858 16292604))) (.lf 21690653 21690653))) (.spC (.spT (.lf 27199624 27199624) (.lf 29696350 30159531)) (.spT (.lf 27191479 27191479) (.lf 29681828 30159531)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228788768022662245404500819968, 0, true⟩) (by decide +kernel) c4_B0c_sub_159_p0 c4_B0c_sub_159_p1) c4_B0c_sub_159_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228943510527572917938863210496, 0, true⟩) (by decide +kernel) c4_B0c_sub_159_p3 c4_B0c_sub_159_p4) c4_B0c_sub_159_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229098253032483590473225601024, 0, true⟩) (by decide +kernel) c4_B0c_sub_159_p6 c4_B0c_sub_159_p7) c4_B0c_sub_159_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229252995537394263007587991552, 0, true⟩) (by decide +kernel) c4_B0c_sub_159_p9 c4_B0c_sub_159_p10) c4_B0c_sub_159_p11)))

private theorem c4_B0c_sub_160_p0 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229407738042304935541950382080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14797984 14797984) (.lf 16047550 16277719)) (.spT (.lf 14786957 14786957) (.lf 16039745 16277719))) (.lf 21676427 21676427)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_160_p1 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229407738042304935541950382080, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14775982 14775982) (.lf 16031909 16262124)) (.spT (.lf 14765057 14765057) (.lf 16016314 16246529))) (.lf 21662438 21662438)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_160_p2 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27183597 27183597) (.lf 29681906 30137430)) (.spT (.lf 27175977 27175977) (.lf 29681906 30137430))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_160_p3 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229562480547215608076312772608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14754183 14754183) (.lf 16016261 16246611)) (.spT (.lf 14743360 14743360) (.lf 16000681 16231031))) (.lf 21648682 21648682)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_160_p4 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229562480547215608076312772608, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14732586 14732586) (.lf 15985070 16223248)) (.spT (.lf 14721863 14721863) (.lf 15985070 16215466))) (.lf 21635159 21635159)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_160_p5 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27168616 27168616) (.lf 29681920 30137359)) (.spT (.lf 27161511 27161511) (.lf 29681920 30137359))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_160_p6 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229717223052126280610675163136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14711189 14711189) (.lf 15969483 16201450)) (.spT (.lf 14700565 14700565) (.lf 15961704 16185893))) (.lf 21621866 21621866)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_160_p7 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229717223052126280610675163136, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14689990 14689990) (.lf 15946116 16178122)) (.spT (.lf 14679464 14679464) (.lf 15938345 16170351))) (.lf 21608802 21608802)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_160_p8 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27154662 27154662) (.lf 29681906 30137302)) (.spT (.lf 27148067 27148067) (.lf 29667420 30122816))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_160_p9 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229871965557036953145037553664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14668987 14668987) (.lf 15928180 16163714)) (.spT (.lf 14658559 14658559) (.lf 15920395 16148144))) (.lf 21595964 21595964)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_160_p10 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229871965557036953145037553664, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14648179 14648179) (.lf 15907235 16142739)) (.spT (.lf 14637847 14637847) (.lf 15907235 16134980))) (.lf 21583352 21583352)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_160_p11 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27141722 27141722) (.lf 29652941 30111615)) (.spT (.lf 27135628 27135628) (.lf 29652941 30111615))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_160 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14797984 14797984) (.lf 16047550 16277719)) (.spT (.lf 14786957 14786957) (.lf 16039745 16277719))) (.lf 21676427 21676427)) (.spT (.spC (.spT (.lf 14775982 14775982) (.lf 16031909 16262124)) (.spT (.lf 14765057 14765057) (.lf 16016314 16246529))) (.lf 21662438 21662438))) (.spC (.spT (.lf 27183597 27183597) (.lf 29681906 30137430)) (.spT (.lf 27175977 27175977) (.lf 29681906 30137430)))) (.spT (.spC (.spT (.spC (.spT (.lf 14754183 14754183) (.lf 16016261 16246611)) (.spT (.lf 14743360 14743360) (.lf 16000681 16231031))) (.lf 21648682 21648682)) (.spT (.spC (.spT (.lf 14732586 14732586) (.lf 15985070 16223248)) (.spT (.lf 14721863 14721863) (.lf 15985070 16215466))) (.lf 21635159 21635159))) (.spC (.spT (.lf 27168616 27168616) (.lf 29681920 30137359)) (.spT (.lf 27161511 27161511) (.lf 29681920 30137359))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14711189 14711189) (.lf 15969483 16201450)) (.spT (.lf 14700565 14700565) (.lf 15961704 16185893))) (.lf 21621866 21621866)) (.spT (.spC (.spT (.lf 14689990 14689990) (.lf 15946116 16178122)) (.spT (.lf 14679464 14679464) (.lf 15938345 16170351))) (.lf 21608802 21608802))) (.spC (.spT (.lf 27154662 27154662) (.lf 29681906 30137302)) (.spT (.lf 27148067 27148067) (.lf 29667420 30122816)))) (.spT (.spC (.spT (.spC (.spT (.lf 14668987 14668987) (.lf 15928180 16163714)) (.spT (.lf 14658559 14658559) (.lf 15920395 16148144))) (.lf 21595964 21595964)) (.spT (.spC (.spT (.lf 14648179 14648179) (.lf 15907235 16142739)) (.spT (.lf 14637847 14637847) (.lf 15907235 16134980))) (.lf 21583352 21583352))) (.spC (.spT (.lf 27141722 27141722) (.lf 29652941 30111615)) (.spT (.lf 27135628 27135628) (.lf 29652941 30111615)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229407738042304935541950382080, 0, true⟩) (by decide +kernel) c4_B0c_sub_160_p0 c4_B0c_sub_160_p1) c4_B0c_sub_160_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229562480547215608076312772608, 0, true⟩) (by decide +kernel) c4_B0c_sub_160_p3 c4_B0c_sub_160_p4) c4_B0c_sub_160_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229717223052126280610675163136, 0, true⟩) (by decide +kernel) c4_B0c_sub_160_p6 c4_B0c_sub_160_p7) c4_B0c_sub_160_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229871965557036953145037553664, 0, true⟩) (by decide +kernel) c4_B0c_sub_160_p9 c4_B0c_sub_160_p10) c4_B0c_sub_160_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 712356696 776918308) (.lf 712356696 776918308)) (.spC (.lf 857281794 948681387) (.lf 857281794 948681387))) (.spT (.spC (.lf 734180052 793678354) (.lf 734180052 793678354)) (.lf 884497089 968520801))) (.spC (.spT (.lf 999954778 1123334454) (.lf 1137735603 1296604280)) (.spT (.lf 1032723902 1143880717) (.lf 1175019888 1318516701)))) = true) ∧
    (evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.spT (.lf 1271900857 1469606089) (.lf 1337193509 1555792389)) (.lf 1358418803 1569058198)) (.spC (.lf 1587055582 1898957316) (.lf 1613847980 1911565503))) (.spT (.spC (.lf 1848410142 2245728647) (.lf 1848410142 2245728647)) (.spC (.lf 2070832940 2575527967) (.lf 2103189704 2587661754)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15392397 15392397) (.lf 16582530 16858747)) (.spT (.lf 15378606 15378606) (.lf 16574441 16850658))) (.lf 22087921 22087921)) (.spT (.spC (.spT (.lf 15364880 15364880) (.lf 16558204 16834488)) (.spT (.lf 15351218 15351218) (.lf 16550127 16818333))) (.lf 22067658 22067658))) (.spC (.spT (.lf 27449864 27449864) (.lf 29850863 30374688)) (.spT (.lf 27435352 27435352) (.lf 29836288 30360112)))) (.spT (.spC (.spT (.spC (.spT (.lf 15337620 15337620) (.lf 16533227 16807972)) (.spT (.lf 15324086 15324086) (.lf 16525158 16791835))) (.lf 22047685 22047685)) (.spT (.spC (.spT (.lf 15310615 15310615) (.lf 16509020 16778594)) (.spT (.lf 15297207 15297207) (.lf 16492890 16770529))) (.lf 22027999 22027999))) (.spC (.spT (.lf 27421157 27421157) (.lf 29821726 30348046)) (.spT (.lf 27407276 27407276) (.lf 29821726 30333484))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15283861 15283861) (.lf 16483972 16750916)) (.spT (.lf 15270578 15270578) (.lf 16467874 16742867))) (.lf 22008597 22008597)) (.spT (.spC (.spT (.lf 15257357 15257357) (.lf 16454624 16728348)) (.spT (.lf 15244197 15244197) (.lf 16446597 16712295))) (.lf 21989477 21989477))) (.spC (.spT (.lf 27393705 27393705) (.lf 29811362 30322974)) (.spT (.lf 27380443 27380443) (.lf 29796799 30308411)))) (.spT (.spC (.spT (.spC (.spT (.lf 15231099 15231099) (.lf 16438551 16704447)) (.spT (.lf 15218061 15218061) (.lf 16422513 16688409))) (.lf 21970635 21970635)) (.spT (.spC (.spT (.lf 15205085 15205085) (.lf 16414495 16680457)) (.spT (.lf 15192169 15192169) (.lf 16398480 16664442))) (.lf 21952070 21952070))) (.spC (.spT (.lf 27367485 27367485) (.lf 29796799 30308271)) (.spT (.lf 27354830 27354830) (.lf 29782256 30293729)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15179313 15179313) (.lf 16390473 16653986)) (.spT (.lf 15166517 15166517) (.lf 16374475 16637987))) (.lf 21933779 21933779)) (.spT (.spC (.spT (.lf 15153780 15153780) (.lf 16366468 16630024)) (.spT (.lf 15141103 15141103) (.lf 16358476 16614042))) (.lf 21915759 21915759))) (.spC (.spT (.lf 27342476 27342476) (.lf 29782242 30281712)) (.spT (.lf 27330418 27330418) (.lf 29767714 30267184)))) (.spT (.spC (.spT (.spC (.spT (.lf 15128485 15128485) (.lf 16342509 16600977)) (.spT (.lf 15115925 15115925) (.lf 16326542 16592994))) (.lf 21898007 21898007)) (.spT (.spC (.spT (.lf 15103424 15103424) (.lf 16321278 16582328)) (.spT (.lf 15090980 15090980) (.lf 16313317 16566405))) (.lf 21880523 21880523))) (.spC (.spT (.lf 27318655 27318655) (.lf 29767686 30267063)) (.spT (.lf 27307185 27307185) (.lf 29753172 30252549))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15078595 15078595) (.lf 16295241 16555156)) (.spT (.lf 15066267 15066267) (.lf 16287288 16547203))) (.lf 21863302 21863302)) (.spT (.spC (.spT (.lf 15053996 15053996) (.lf 16271444 16531432)) (.spT (.lf 15041783 15041783) (.lf 16263507 16515557))) (.lf 21846343 21846343))) (.spC (.spT (.lf 27296005 27296005) (.lf 29761216 30248585)) (.spT (.lf 27285111 27285111) (.lf 29746670 30234039)))) (.spT (.spC (.spT (.spC (.spT (.lf 15029626 15029626) (.lf 16255539 16507751)) (.spT (.lf 15017525 15017525) (.lf 16247606 16499817))) (.lf 21829643 21829643)) (.spT (.spC (.spT (.lf 15005481 15005481) (.lf 16226426 16476136)) (.spT (.lf 14993492 14993492) (.lf 16226426 16476136))) (.lf 21813201 21813201))) (.spC (.spT (.lf 27274503 27274503) (.lf 29732166 30219397)) (.spT (.lf 27264178 27264178) (.lf 29732166 30219397)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14981559 14981559) (.lf 16210598 16460424)) (.spT (.lf 14969682 14969682) (.lf 16194799 16444624))) (.lf 21797013 21797013)) (.spT (.spC (.spT (.lf 14957859 14957859) (.lf 16186891 16435429)) (.spT (.lf 14946091 14946091) (.lf 16178999 16419645))) (.lf 21781078 21781078))) (.spC (.spT (.lf 27254133 27254133) (.lf 29717676 30204790)) (.spT (.lf 27244366 27244366) (.lf 29717676 30204790)))) (.spT (.spC (.spT (.spC (.spT (.lf 14934378 14934378) (.lf 16163207 16415642)) (.spT (.lf 14922719 14922719) (.lf 16163207 16399873))) (.lf 21765393 21765393)) (.spT (.spC (.spT (.lf 14911115 14911115) (.lf 16155311 16398546)) (.spT (.lf 14899564 14899564) (.lf 16139549 16382784))) (.lf 21749957 21749957))) (.spC (.spT (.lf 27234874 27234874) (.lf 29717676 30192882)) (.spT (.lf 27225657 27225657) (.lf 29703173 30178378))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14888066 14888066) (.lf 16131646 16375041)) (.spT (.lf 14876622 14876622) (.lf 16115907 16359303))) (.lf 21734767 21734767)) (.spT (.spC (.spT (.lf 14865231 14865231) (.lf 16108008 16351444)) (.spT (.lf 14853892 14853892) (.lf 16092285 16335721))) (.lf 21719821 21719821))) (.spC (.spT (.lf 27216710 27216710) (.lf 29703144 30178263)) (.spT (.lf 27208033 27208033) (.lf 29703144 30178263)))) (.spT (.spC (.spT (.spC (.spT (.lf 14842607 14842607) (.lf 16084446 16324008)) (.spT (.lf 14831373 14831373) (.lf 16076589 16324008))) (.lf 21705117 21705117)) (.spT (.spC (.spT (.lf 14820192 14820192) (.lf 16060858 16308304)) (.spT (.lf 14809062 14809062) (.lf 16060858 16292604))) (.lf 21690653 21690653))) (.spC (.spT (.lf 27199624 27199624) (.lf 29696350 30159531)) (.spT (.lf 27191479 27191479) (.lf 29681828 30159531)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14797984 14797984) (.lf 16047550 16277719)) (.spT (.lf 14786957 14786957) (.lf 16039745 16277719))) (.lf 21676427 21676427)) (.spT (.spC (.spT (.lf 14775982 14775982) (.lf 16031909 16262124)) (.spT (.lf 14765057 14765057) (.lf 16016314 16246529))) (.lf 21662438 21662438))) (.spC (.spT (.lf 27183597 27183597) (.lf 29681906 30137430)) (.spT (.lf 27175977 27175977) (.lf 29681906 30137430)))) (.spT (.spC (.spT (.spC (.spT (.lf 14754183 14754183) (.lf 16016261 16246611)) (.spT (.lf 14743360 14743360) (.lf 16000681 16231031))) (.lf 21648682 21648682)) (.spT (.spC (.spT (.lf 14732586 14732586) (.lf 15985070 16223248)) (.spT (.lf 14721863 14721863) (.lf 15985070 16215466))) (.lf 21635159 21635159))) (.spC (.spT (.lf 27168616 27168616) (.lf 29681920 30137359)) (.spT (.lf 27161511 27161511) (.lf 29681920 30137359))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14711189 14711189) (.lf 15969483 16201450)) (.spT (.lf 14700565 14700565) (.lf 15961704 16185893))) (.lf 21621866 21621866)) (.spT (.spC (.spT (.lf 14689990 14689990) (.lf 15946116 16178122)) (.spT (.lf 14679464 14679464) (.lf 15938345 16170351))) (.lf 21608802 21608802))) (.spC (.spT (.lf 27154662 27154662) (.lf 29681906 30137302)) (.spT (.lf 27148067 27148067) (.lf 29667420 30122816)))) (.spT (.spC (.spT (.spC (.spT (.lf 14668987 14668987) (.lf 15928180 16163714)) (.spT (.lf 14658559 14658559) (.lf 15920395 16148144))) (.lf 21595964 21595964)) (.spT (.spC (.spT (.lf 14648179 14648179) (.lf 15907235 16142739)) (.spT (.lf 14637847 14637847) (.lf 15907235 16134980))) (.lf 21583352 21583352))) (.spC (.spT (.lf 27141722 27141722) (.lf 29652941 30111615)) (.spT (.lf 27135628 27135628) (.lf 29652941 30111615)))))) = true) :=
  ⟨c4_B0c_sub_154, c4_B0c_sub_155, c4_B0c_bot_s1_3, c4_B0c_sub_157, c4_B0c_sub_158, c4_B0c_sub_159, c4_B0c_sub_160⟩
