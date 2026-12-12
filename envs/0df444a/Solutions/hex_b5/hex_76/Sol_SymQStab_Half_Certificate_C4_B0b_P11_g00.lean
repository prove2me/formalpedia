-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P11_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:23:08.096621+00:00
-- url     : https://prove2.me/submissions/1937f109-4739-44cf-a276-bc030b41c8e6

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_167_p0 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.spT (.lf 1271600668 1458792594) (.lf 1402155151 1631124512)) (.spT (.lf 1314577231 1485157851) (.lf 1382060662 1571536642))) (.spC (.spT (.lf 1527732498 1801530556) (.lf 1589835445 1888474682)) (.spT (.lf 1577797218 1823941888) (.lf 1641935316 1913735226)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_167_p1 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1826332294 2228612083) (.lf 1884196287 2250311081)) (.spC (.spT (.lf 2044072581 2560369647) (.lf 2099965190 2648200891)) (.spT (.lf 2110925301 2578602208) (.lf 2164523014 2656937326)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_167 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.spT (.lf 1271600668 1458792594) (.lf 1402155151 1631124512)) (.spT (.lf 1314577231 1485157851) (.lf 1382060662 1571536642))) (.spC (.spT (.lf 1527732498 1801530556) (.lf 1589835445 1888474682)) (.spT (.lf 1577797218 1823941888) (.lf 1641935316 1913735226)))) (.spT (.spC (.lf 1826332294 2228612083) (.lf 1884196287 2250311081)) (.spC (.spT (.lf 2044072581 2560369647) (.lf 2099965190 2648200891)) (.spT (.lf 2110925301 2578602208) (.lf 2164523014 2656937326))))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0b_sub_167_p0 c4_B0b_sub_167_p1)

theorem c4_B0b_bot_s1_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0b_sub_169_p0 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227550827983376865129601695744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15315408 15315408) (.lf 16555527 16721047)) (.spT (.lf 15301686 15301686) (.lf 16547451 16712971))) (.lf 21977442 21977442)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_169_p1 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227550827983376865129601695744, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15288028 15288028) (.lf 16539375 16706213)) (.spT (.lf 15274435 15274435) (.lf 16523231 16690069))) (.lf 21957281 21957281)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_169_p2 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27312565 27312565) (.lf 29803689 30140929)) (.spT (.lf 27298126 27298126) (.lf 29789130 30126370))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_169_p3 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227705570488287537663964086272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15260905 15260905) (.lf 16515171 16678547)) (.spT (.lf 15247438 15247438) (.lf 16499051 16662427))) (.lf 21937407 21937407)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_169_p4 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227705570488287537663964086272, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15234034 15234034) (.lf 16482931 16646350)) (.spT (.lf 15220693 15220693) (.lf 16474882 16638301))) (.lf 21917820 21917820)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_169_p5 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27284002 27284002) (.lf 29789151 30111740)) (.spT (.lf 27270190 27270190) (.lf 29774613 30097201))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_169_p6 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227860312993198210198326476800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15207414 15207414) (.lf 16463331 16622483)) (.spT (.lf 15194198 15194198) (.lf 16447269 16614452))) (.lf 21898515 21898515)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_169_p7 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227860312993198210198326476800, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15181042 15181042) (.lf 16439254 16603859)) (.spT (.lf 15167949 15167949) (.lf 16423208 16587812))) (.lf 21879490 21879490)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_169_p8 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27256688 27256688) (.lf 29764229 30086738)) (.spT (.lf 27243491 27243491) (.lf 29764229 30086738))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_169_p9 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228015055498108882732688867328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15154916 15154916) (.lf 16412573 16566642)) (.spT (.lf 15141944 15141944) (.lf 16396560 16558636))) (.lf 21860742 21860742)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_169_p10 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228015055498108882732688867328, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15129032 15129032) (.lf 16388543 16551978)) (.spT (.lf 15116181 15116181) (.lf 16380548 16535989))) (.lf 21842270 21842270)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_169_p11 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27230599 27230599) (.lf 29749703 30074753)) (.spT (.lf 27218007 27218007) (.lf 29735177 30060226))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_169 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15315408 15315408) (.lf 16555527 16721047)) (.spT (.lf 15301686 15301686) (.lf 16547451 16712971))) (.lf 21977442 21977442)) (.spT (.spC (.spT (.lf 15288028 15288028) (.lf 16539375 16706213)) (.spT (.lf 15274435 15274435) (.lf 16523231 16690069))) (.lf 21957281 21957281))) (.spC (.spT (.lf 27312565 27312565) (.lf 29803689 30140929)) (.spT (.lf 27298126 27298126) (.lf 29789130 30126370)))) (.spT (.spC (.spT (.spC (.spT (.lf 15260905 15260905) (.lf 16515171 16678547)) (.spT (.lf 15247438 15247438) (.lf 16499051 16662427))) (.lf 21937407 21937407)) (.spT (.spC (.spT (.lf 15234034 15234034) (.lf 16482931 16646350)) (.spT (.lf 15220693 15220693) (.lf 16474882 16638301))) (.lf 21917820 21917820))) (.spC (.spT (.lf 27284002 27284002) (.lf 29789151 30111740)) (.spT (.lf 27270190 27270190) (.lf 29774613 30097201))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15207414 15207414) (.lf 16463331 16622483)) (.spT (.lf 15194198 15194198) (.lf 16447269 16614452))) (.lf 21898515 21898515)) (.spT (.spC (.spT (.lf 15181042 15181042) (.lf 16439254 16603859)) (.spT (.lf 15167949 15167949) (.lf 16423208 16587812))) (.lf 21879490 21879490))) (.spC (.spT (.lf 27256688 27256688) (.lf 29764229 30086738)) (.spT (.lf 27243491 27243491) (.lf 29764229 30086738)))) (.spT (.spC (.spT (.spC (.spT (.lf 15154916 15154916) (.lf 16412573 16566642)) (.spT (.lf 15141944 15141944) (.lf 16396560 16558636))) (.lf 21860742 21860742)) (.spT (.spC (.spT (.lf 15129032 15129032) (.lf 16388543 16551978)) (.spT (.lf 15116181 15116181) (.lf 16380548 16535989))) (.lf 21842270 21842270))) (.spC (.spT (.lf 27230599 27230599) (.lf 29749703 30074753)) (.spT (.lf 27218007 27218007) (.lf 29735177 30060226)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227550827983376865129601695744, 0, true⟩) (by decide +kernel) c4_B0b_sub_169_p0 c4_B0b_sub_169_p1) c4_B0b_sub_169_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227705570488287537663964086272, 0, true⟩) (by decide +kernel) c4_B0b_sub_169_p3 c4_B0b_sub_169_p4) c4_B0b_sub_169_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227860312993198210198326476800, 0, true⟩) (by decide +kernel) c4_B0b_sub_169_p6 c4_B0b_sub_169_p7) c4_B0b_sub_169_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228015055498108882732688867328, 0, true⟩) (by decide +kernel) c4_B0b_sub_169_p9 c4_B0b_sub_169_p10) c4_B0b_sub_169_p11)))

private theorem c4_B0b_sub_170_p0 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228169798003019555267051257856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15103389 15103389) (.lf 16364516 16525678)) (.spT (.lf 15090657 15090657) (.lf 16356530 16517691))) (.lf 21824070 21824070)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_170_p1 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228169798003019555267051257856, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15077984 15077984) (.lf 16340549 16501738)) (.spT (.lf 15065370 15065370) (.lf 16332570 16485781))) (.lf 21806140 21806140)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_170_p2 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27205714 27205714) (.lf 29735077 30049647)) (.spT (.lf 27193717 27193717) (.lf 29720572 30035142))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_170_p3 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228324540507930227801413648384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15052815 15052815) (.lf 16315631 16476750)) (.spT (.lf 15040318 15040318) (.lf 16307660 16460809))) (.lf 21788478 21788478)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_170_p4 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228324540507930227801413648384, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15027879 15027879) (.lf 16294447 16452890)) (.spT (.lf 15015498 15015498) (.lf 16286502 16444945))) (.lf 21771081 21771081)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_170_p5 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27182013 27182013) (.lf 29710117 30035073)) (.spT (.lf 27170600 27170600) (.lf 29710117 30020559))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_170_p6 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228479283012840900335776038912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15003175 15003175) (.lf 16271588 16428990)) (.spT (.lf 14990909 14990909) (.lf 16263651 16421053))) (.lf 21753946 21753946)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_170_p7 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228479283012840900335776038912, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14978699 14978699) (.lf 16250284 16406400)) (.spT (.lf 14966547 14966547) (.lf 16234461 16390577))) (.lf 21737072 21737072)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_170_p8 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27159476 27159476) (.lf 29699596 30006028)) (.spT (.lf 27148637 27148637) (.lf 29699596 30006028))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_170_p9 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228634025517751572870138429440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14954451 14954451) (.lf 16232355 16388471)) (.spT (.lf 14942411 14942411) (.lf 16216550 16372665))) (.lf 21720456 21720456)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_170_p10 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228634025517751572870138429440, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14930426 14930426) (.lf 16200744 16356875)) (.spT (.lf 14918498 14918498) (.lf 16200744 16348980))) (.lf 21704096 21704096)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_170_p11 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27138082 27138082) (.lf 29685109 29999361)) (.spT (.lf 27127808 27127808) (.lf 29685109 29984859))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_170 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15103389 15103389) (.lf 16364516 16525678)) (.spT (.lf 15090657 15090657) (.lf 16356530 16517691))) (.lf 21824070 21824070)) (.spT (.spC (.spT (.lf 15077984 15077984) (.lf 16340549 16501738)) (.spT (.lf 15065370 15065370) (.lf 16332570 16485781))) (.lf 21806140 21806140))) (.spC (.spT (.lf 27205714 27205714) (.lf 29735077 30049647)) (.spT (.lf 27193717 27193717) (.lf 29720572 30035142)))) (.spT (.spC (.spT (.spC (.spT (.lf 15052815 15052815) (.lf 16315631 16476750)) (.spT (.lf 15040318 15040318) (.lf 16307660 16460809))) (.lf 21788478 21788478)) (.spT (.spC (.spT (.lf 15027879 15027879) (.lf 16294447 16452890)) (.spT (.lf 15015498 15015498) (.lf 16286502 16444945))) (.lf 21771081 21771081))) (.spC (.spT (.lf 27182013 27182013) (.lf 29710117 30035073)) (.spT (.lf 27170600 27170600) (.lf 29710117 30020559))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15003175 15003175) (.lf 16271588 16428990)) (.spT (.lf 14990909 14990909) (.lf 16263651 16421053))) (.lf 21753946 21753946)) (.spT (.spC (.spT (.lf 14978699 14978699) (.lf 16250284 16406400)) (.spT (.lf 14966547 14966547) (.lf 16234461 16390577))) (.lf 21737072 21737072))) (.spC (.spT (.lf 27159476 27159476) (.lf 29699596 30006028)) (.spT (.lf 27148637 27148637) (.lf 29699596 30006028)))) (.spT (.spC (.spT (.spC (.spT (.lf 14954451 14954451) (.lf 16232355 16388471)) (.spT (.lf 14942411 14942411) (.lf 16216550 16372665))) (.lf 21720456 21720456)) (.spT (.spC (.spT (.lf 14930426 14930426) (.lf 16200744 16356875)) (.spT (.lf 14918498 14918498) (.lf 16200744 16348980))) (.lf 21704096 21704096))) (.spC (.spT (.lf 27138082 27138082) (.lf 29685109 29999361)) (.spT (.lf 27127808 27127808) (.lf 29685109 29984859)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228169798003019555267051257856, 0, true⟩) (by decide +kernel) c4_B0b_sub_170_p0 c4_B0b_sub_170_p1) c4_B0b_sub_170_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228324540507930227801413648384, 0, true⟩) (by decide +kernel) c4_B0b_sub_170_p3 c4_B0b_sub_170_p4) c4_B0b_sub_170_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228479283012840900335776038912, 0, true⟩) (by decide +kernel) c4_B0b_sub_170_p6 c4_B0b_sub_170_p7) c4_B0b_sub_170_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228634025517751572870138429440, 0, true⟩) (by decide +kernel) c4_B0b_sub_170_p9 c4_B0b_sub_170_p10) c4_B0b_sub_170_p11)))

private theorem c4_B0b_sub_171_p0 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228788768022662245404500819968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14906625 14906625) (.lf 16185080 16334685)) (.spT (.lf 14894806 14894806) (.lf 16169305 16326797))) (.lf 21687989 21687989)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_171_p1 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228788768022662245404500819968, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14883043 14883043) (.lf 16161395 16311045)) (.spT (.lf 14871334 14871334) (.lf 16153519 16303169))) (.lf 21672133 21672133)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_171_p2 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27117813 27117813) (.lf 29670896 29985032)) (.spT (.lf 27108095 27108095) (.lf 29670896 29970544))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_171_p3 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423228943510527572917938863210496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14859680 14859680) (.lf 16137763 16292725)) (.spT (.lf 14848079 14848079) (.lf 16137763 16284853))) (.lf 21656527 21656527)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_171_p4 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228943510527572917938863210496, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14836532 14836532) (.lf 16122004 16269124)) (.spT (.lf 14825039 14825039) (.lf 16114139 16261260))) (.lf 21641168 21641168)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_171_p5 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27098651 27098651) (.lf 29656408 29958636)) (.spT (.lf 27089479 27089479) (.lf 29656408 29958636))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_171_p6 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229098253032483590473225601024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14813599 14813599) (.lf 16098411 16245618)) (.spT (.lf 14802212 14802212) (.lf 16090554 16237762))) (.lf 21626054 21626054)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_171_p7 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229098253032483590473225601024, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14790878 14790878) (.lf 16082674 16229913)) (.spT (.lf 14779596 14779596) (.lf 16066976 16214214))) (.lf 21611183 21611183)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_171_p8 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27080578 27080578) (.lf 29656380 29958544)) (.spT (.lf 27071944 27071944) (.lf 29641920 29944084))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_171_p9 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229252995537394263007587991552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14768367 14768367) (.lf 16059135 16205117)) (.spT (.lf 14757190 14757190) (.lf 16051293 16197276))) (.lf 21596552 21596552)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_171_p10 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229252995537394263007587991552, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14746064 14746064) (.lf 16035588 16180189)) (.spT (.lf 14734990 14734990) (.lf 16027754 16180189))) (.lf 21582161 21582161)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_171_p11 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27063577 27063577) (.lf 29649632 29944070)) (.spT (.lf 27055473 27055473) (.lf 29635140 29929578))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_171 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14906625 14906625) (.lf 16185080 16334685)) (.spT (.lf 14894806 14894806) (.lf 16169305 16326797))) (.lf 21687989 21687989)) (.spT (.spC (.spT (.lf 14883043 14883043) (.lf 16161395 16311045)) (.spT (.lf 14871334 14871334) (.lf 16153519 16303169))) (.lf 21672133 21672133))) (.spC (.spT (.lf 27117813 27117813) (.lf 29670896 29985032)) (.spT (.lf 27108095 27108095) (.lf 29670896 29970544)))) (.spT (.spC (.spT (.spC (.spT (.lf 14859680 14859680) (.lf 16137763 16292725)) (.spT (.lf 14848079 14848079) (.lf 16137763 16284853))) (.lf 21656527 21656527)) (.spT (.spC (.spT (.lf 14836532 14836532) (.lf 16122004 16269124)) (.spT (.lf 14825039 14825039) (.lf 16114139 16261260))) (.lf 21641168 21641168))) (.spC (.spT (.lf 27098651 27098651) (.lf 29656408 29958636)) (.spT (.lf 27089479 27089479) (.lf 29656408 29958636))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14813599 14813599) (.lf 16098411 16245618)) (.spT (.lf 14802212 14802212) (.lf 16090554 16237762))) (.lf 21626054 21626054)) (.spT (.spC (.spT (.lf 14790878 14790878) (.lf 16082674 16229913)) (.spT (.lf 14779596 14779596) (.lf 16066976 16214214))) (.lf 21611183 21611183))) (.spC (.spT (.lf 27080578 27080578) (.lf 29656380 29958544)) (.spT (.lf 27071944 27071944) (.lf 29641920 29944084)))) (.spT (.spC (.spT (.spC (.spT (.lf 14768367 14768367) (.lf 16059135 16205117)) (.spT (.lf 14757190 14757190) (.lf 16051293 16197276))) (.lf 21596552 21596552)) (.spT (.spC (.spT (.lf 14746064 14746064) (.lf 16035588 16180189)) (.spT (.lf 14734990 14734990) (.lf 16027754 16180189))) (.lf 21582161 21582161))) (.spC (.spT (.lf 27063577 27063577) (.lf 29649632 29944070)) (.spT (.lf 27055473 27055473) (.lf 29635140 29929578)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228788768022662245404500819968, 0, true⟩) (by decide +kernel) c4_B0b_sub_171_p0 c4_B0b_sub_171_p1) c4_B0b_sub_171_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228943510527572917938863210496, 0, true⟩) (by decide +kernel) c4_B0b_sub_171_p3 c4_B0b_sub_171_p4) c4_B0b_sub_171_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229098253032483590473225601024, 0, true⟩) (by decide +kernel) c4_B0b_sub_171_p6 c4_B0b_sub_171_p7) c4_B0b_sub_171_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229252995537394263007587991552, 0, true⟩) (by decide +kernel) c4_B0b_sub_171_p9 c4_B0b_sub_171_p10) c4_B0b_sub_171_p11)))

private theorem c4_B0b_sub_172_p0 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229407738042304935541950382080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14723968 14723968) (.lf 16017472 16161090)) (.spT (.lf 14712996 14712996) (.lf 16001815 16145433))) (.lf 21568006 21568006)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_172_p1 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229407738042304935541950382080, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14702075 14702075) (.lf 16001860 16145504)) (.spT (.lf 14691205 14691205) (.lf 15986218 16129862))) (.lf 21554086 21554086)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_172_p2 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27047631 27047631) (.lf 29635133 29917728)) (.spT (.lf 27040048 27040048) (.lf 29635133 29917728))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_172_p3 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229562480547215608076312772608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14680386 14680386) (.lf 15986241 16126830)) (.spT (.lf 14669616 14669616) (.lf 15970614 16111204))) (.lf 21540400 21540400)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_172_p4 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229562480547215608076312772608, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14658897 14658897) (.lf 15959881 16095577)) (.spT (.lf 14648227 14648227) (.lf 15944341 16095577))) (.lf 21526944 21526944)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_172_p5 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27032724 27032724) (.lf 29620677 29910773)) (.spT (.lf 27025655 27025655) (.lf 29620677 29910773))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_172_p6 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229717223052126280610675163136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14637607 14637607) (.lf 15936563 16081847)) (.spT (.lf 14627036 14627036) (.lf 15928796 16066314))) (.lf 21513718 21513718)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_172_p7 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229717223052126280610675163136, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14616514 14616514) (.lf 15921000 16059902)) (.spT (.lf 14606040 14606040) (.lf 15905482 16052143))) (.lf 21500719 21500719)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_172_p8 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27018840 27018840) (.lf 29620691 29910755)) (.spT (.lf 27012278 27012278) (.lf 29620691 29910755))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_172_p9 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229871965557036953145037553664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14595616 14595616) (.lf 15905459 16044445)) (.spT (.lf 14585240 14585240) (.lf 15889957 16028943))) (.lf 21487946 21487946)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_172_p10 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229871965557036953145037553664, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14574912 14574912) (.lf 15889912 16026192)) (.spT (.lf 14564632 14564632) (.lf 15874424 16010705))) (.lf 21475396 21475396)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_172_p11 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27005965 27005965) (.lf 29620677 29903131)) (.spT (.lf 26999901 26999901) (.lf 29620677 29903131))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_172 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14723968 14723968) (.lf 16017472 16161090)) (.spT (.lf 14712996 14712996) (.lf 16001815 16145433))) (.lf 21568006 21568006)) (.spT (.spC (.spT (.lf 14702075 14702075) (.lf 16001860 16145504)) (.spT (.lf 14691205 14691205) (.lf 15986218 16129862))) (.lf 21554086 21554086))) (.spC (.spT (.lf 27047631 27047631) (.lf 29635133 29917728)) (.spT (.lf 27040048 27040048) (.lf 29635133 29917728)))) (.spT (.spC (.spT (.spC (.spT (.lf 14680386 14680386) (.lf 15986241 16126830)) (.spT (.lf 14669616 14669616) (.lf 15970614 16111204))) (.lf 21540400 21540400)) (.spT (.spC (.spT (.lf 14658897 14658897) (.lf 15959881 16095577)) (.spT (.lf 14648227 14648227) (.lf 15944341 16095577))) (.lf 21526944 21526944))) (.spC (.spT (.lf 27032724 27032724) (.lf 29620677 29910773)) (.spT (.lf 27025655 27025655) (.lf 29620677 29910773))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14637607 14637607) (.lf 15936563 16081847)) (.spT (.lf 14627036 14627036) (.lf 15928796 16066314))) (.lf 21513718 21513718)) (.spT (.spC (.spT (.lf 14616514 14616514) (.lf 15921000 16059902)) (.spT (.lf 14606040 14606040) (.lf 15905482 16052143))) (.lf 21500719 21500719))) (.spC (.spT (.lf 27018840 27018840) (.lf 29620691 29910755)) (.spT (.lf 27012278 27012278) (.lf 29620691 29910755)))) (.spT (.spC (.spT (.spC (.spT (.lf 14595616 14595616) (.lf 15905459 16044445)) (.spT (.lf 14585240 14585240) (.lf 15889957 16028943))) (.lf 21487946 21487946)) (.spT (.spC (.spT (.lf 14574912 14574912) (.lf 15889912 16026192)) (.spT (.lf 14564632 14564632) (.lf 15874424 16010705))) (.lf 21475396 21475396))) (.spC (.spT (.lf 27005965 27005965) (.lf 29620677 29903131)) (.spT (.lf 26999901 26999901) (.lf 29620677 29903131)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229407738042304935541950382080, 0, true⟩) (by decide +kernel) c4_B0b_sub_172_p0 c4_B0b_sub_172_p1) c4_B0b_sub_172_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229562480547215608076312772608, 0, true⟩) (by decide +kernel) c4_B0b_sub_172_p3 c4_B0b_sub_172_p4) c4_B0b_sub_172_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229717223052126280610675163136, 0, true⟩) (by decide +kernel) c4_B0b_sub_172_p6 c4_B0b_sub_172_p7) c4_B0b_sub_172_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229871965557036953145037553664, 0, true⟩) (by decide +kernel) c4_B0b_sub_172_p9 c4_B0b_sub_172_p10) c4_B0b_sub_172_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.spT (.lf 1271600668 1458792594) (.lf 1402155151 1631124512)) (.spT (.lf 1314577231 1485157851) (.lf 1382060662 1571536642))) (.spC (.spT (.lf 1527732498 1801530556) (.lf 1589835445 1888474682)) (.spT (.lf 1577797218 1823941888) (.lf 1641935316 1913735226)))) (.spT (.spC (.lf 1826332294 2228612083) (.lf 1884196287 2250311081)) (.spC (.spT (.lf 2044072581 2560369647) (.lf 2099965190 2648200891)) (.spT (.lf 2110925301 2578602208) (.lf 2164523014 2656937326))))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15315408 15315408) (.lf 16555527 16721047)) (.spT (.lf 15301686 15301686) (.lf 16547451 16712971))) (.lf 21977442 21977442)) (.spT (.spC (.spT (.lf 15288028 15288028) (.lf 16539375 16706213)) (.spT (.lf 15274435 15274435) (.lf 16523231 16690069))) (.lf 21957281 21957281))) (.spC (.spT (.lf 27312565 27312565) (.lf 29803689 30140929)) (.spT (.lf 27298126 27298126) (.lf 29789130 30126370)))) (.spT (.spC (.spT (.spC (.spT (.lf 15260905 15260905) (.lf 16515171 16678547)) (.spT (.lf 15247438 15247438) (.lf 16499051 16662427))) (.lf 21937407 21937407)) (.spT (.spC (.spT (.lf 15234034 15234034) (.lf 16482931 16646350)) (.spT (.lf 15220693 15220693) (.lf 16474882 16638301))) (.lf 21917820 21917820))) (.spC (.spT (.lf 27284002 27284002) (.lf 29789151 30111740)) (.spT (.lf 27270190 27270190) (.lf 29774613 30097201))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15207414 15207414) (.lf 16463331 16622483)) (.spT (.lf 15194198 15194198) (.lf 16447269 16614452))) (.lf 21898515 21898515)) (.spT (.spC (.spT (.lf 15181042 15181042) (.lf 16439254 16603859)) (.spT (.lf 15167949 15167949) (.lf 16423208 16587812))) (.lf 21879490 21879490))) (.spC (.spT (.lf 27256688 27256688) (.lf 29764229 30086738)) (.spT (.lf 27243491 27243491) (.lf 29764229 30086738)))) (.spT (.spC (.spT (.spC (.spT (.lf 15154916 15154916) (.lf 16412573 16566642)) (.spT (.lf 15141944 15141944) (.lf 16396560 16558636))) (.lf 21860742 21860742)) (.spT (.spC (.spT (.lf 15129032 15129032) (.lf 16388543 16551978)) (.spT (.lf 15116181 15116181) (.lf 16380548 16535989))) (.lf 21842270 21842270))) (.spC (.spT (.lf 27230599 27230599) (.lf 29749703 30074753)) (.spT (.lf 27218007 27218007) (.lf 29735177 30060226)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15103389 15103389) (.lf 16364516 16525678)) (.spT (.lf 15090657 15090657) (.lf 16356530 16517691))) (.lf 21824070 21824070)) (.spT (.spC (.spT (.lf 15077984 15077984) (.lf 16340549 16501738)) (.spT (.lf 15065370 15065370) (.lf 16332570 16485781))) (.lf 21806140 21806140))) (.spC (.spT (.lf 27205714 27205714) (.lf 29735077 30049647)) (.spT (.lf 27193717 27193717) (.lf 29720572 30035142)))) (.spT (.spC (.spT (.spC (.spT (.lf 15052815 15052815) (.lf 16315631 16476750)) (.spT (.lf 15040318 15040318) (.lf 16307660 16460809))) (.lf 21788478 21788478)) (.spT (.spC (.spT (.lf 15027879 15027879) (.lf 16294447 16452890)) (.spT (.lf 15015498 15015498) (.lf 16286502 16444945))) (.lf 21771081 21771081))) (.spC (.spT (.lf 27182013 27182013) (.lf 29710117 30035073)) (.spT (.lf 27170600 27170600) (.lf 29710117 30020559))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15003175 15003175) (.lf 16271588 16428990)) (.spT (.lf 14990909 14990909) (.lf 16263651 16421053))) (.lf 21753946 21753946)) (.spT (.spC (.spT (.lf 14978699 14978699) (.lf 16250284 16406400)) (.spT (.lf 14966547 14966547) (.lf 16234461 16390577))) (.lf 21737072 21737072))) (.spC (.spT (.lf 27159476 27159476) (.lf 29699596 30006028)) (.spT (.lf 27148637 27148637) (.lf 29699596 30006028)))) (.spT (.spC (.spT (.spC (.spT (.lf 14954451 14954451) (.lf 16232355 16388471)) (.spT (.lf 14942411 14942411) (.lf 16216550 16372665))) (.lf 21720456 21720456)) (.spT (.spC (.spT (.lf 14930426 14930426) (.lf 16200744 16356875)) (.spT (.lf 14918498 14918498) (.lf 16200744 16348980))) (.lf 21704096 21704096))) (.spC (.spT (.lf 27138082 27138082) (.lf 29685109 29999361)) (.spT (.lf 27127808 27127808) (.lf 29685109 29984859)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14906625 14906625) (.lf 16185080 16334685)) (.spT (.lf 14894806 14894806) (.lf 16169305 16326797))) (.lf 21687989 21687989)) (.spT (.spC (.spT (.lf 14883043 14883043) (.lf 16161395 16311045)) (.spT (.lf 14871334 14871334) (.lf 16153519 16303169))) (.lf 21672133 21672133))) (.spC (.spT (.lf 27117813 27117813) (.lf 29670896 29985032)) (.spT (.lf 27108095 27108095) (.lf 29670896 29970544)))) (.spT (.spC (.spT (.spC (.spT (.lf 14859680 14859680) (.lf 16137763 16292725)) (.spT (.lf 14848079 14848079) (.lf 16137763 16284853))) (.lf 21656527 21656527)) (.spT (.spC (.spT (.lf 14836532 14836532) (.lf 16122004 16269124)) (.spT (.lf 14825039 14825039) (.lf 16114139 16261260))) (.lf 21641168 21641168))) (.spC (.spT (.lf 27098651 27098651) (.lf 29656408 29958636)) (.spT (.lf 27089479 27089479) (.lf 29656408 29958636))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14813599 14813599) (.lf 16098411 16245618)) (.spT (.lf 14802212 14802212) (.lf 16090554 16237762))) (.lf 21626054 21626054)) (.spT (.spC (.spT (.lf 14790878 14790878) (.lf 16082674 16229913)) (.spT (.lf 14779596 14779596) (.lf 16066976 16214214))) (.lf 21611183 21611183))) (.spC (.spT (.lf 27080578 27080578) (.lf 29656380 29958544)) (.spT (.lf 27071944 27071944) (.lf 29641920 29944084)))) (.spT (.spC (.spT (.spC (.spT (.lf 14768367 14768367) (.lf 16059135 16205117)) (.spT (.lf 14757190 14757190) (.lf 16051293 16197276))) (.lf 21596552 21596552)) (.spT (.spC (.spT (.lf 14746064 14746064) (.lf 16035588 16180189)) (.spT (.lf 14734990 14734990) (.lf 16027754 16180189))) (.lf 21582161 21582161))) (.spC (.spT (.lf 27063577 27063577) (.lf 29649632 29944070)) (.spT (.lf 27055473 27055473) (.lf 29635140 29929578)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14723968 14723968) (.lf 16017472 16161090)) (.spT (.lf 14712996 14712996) (.lf 16001815 16145433))) (.lf 21568006 21568006)) (.spT (.spC (.spT (.lf 14702075 14702075) (.lf 16001860 16145504)) (.spT (.lf 14691205 14691205) (.lf 15986218 16129862))) (.lf 21554086 21554086))) (.spC (.spT (.lf 27047631 27047631) (.lf 29635133 29917728)) (.spT (.lf 27040048 27040048) (.lf 29635133 29917728)))) (.spT (.spC (.spT (.spC (.spT (.lf 14680386 14680386) (.lf 15986241 16126830)) (.spT (.lf 14669616 14669616) (.lf 15970614 16111204))) (.lf 21540400 21540400)) (.spT (.spC (.spT (.lf 14658897 14658897) (.lf 15959881 16095577)) (.spT (.lf 14648227 14648227) (.lf 15944341 16095577))) (.lf 21526944 21526944))) (.spC (.spT (.lf 27032724 27032724) (.lf 29620677 29910773)) (.spT (.lf 27025655 27025655) (.lf 29620677 29910773))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14637607 14637607) (.lf 15936563 16081847)) (.spT (.lf 14627036 14627036) (.lf 15928796 16066314))) (.lf 21513718 21513718)) (.spT (.spC (.spT (.lf 14616514 14616514) (.lf 15921000 16059902)) (.spT (.lf 14606040 14606040) (.lf 15905482 16052143))) (.lf 21500719 21500719))) (.spC (.spT (.lf 27018840 27018840) (.lf 29620691 29910755)) (.spT (.lf 27012278 27012278) (.lf 29620691 29910755)))) (.spT (.spC (.spT (.spC (.spT (.lf 14595616 14595616) (.lf 15905459 16044445)) (.spT (.lf 14585240 14585240) (.lf 15889957 16028943))) (.lf 21487946 21487946)) (.spT (.spC (.spT (.lf 14574912 14574912) (.lf 15889912 16026192)) (.spT (.lf 14564632 14564632) (.lf 15874424 16010705))) (.lf 21475396 21475396))) (.spC (.spT (.lf 27005965 27005965) (.lf 29620677 29903131)) (.spT (.lf 26999901 26999901) (.lf 29620677 29903131)))))) = true) :=
  ⟨c4_B0b_sub_167, c4_B0b_bot_s1_3, c4_B0b_sub_169, c4_B0b_sub_170, c4_B0b_sub_171, c4_B0b_sub_172⟩
