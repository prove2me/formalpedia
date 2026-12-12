-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P00_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:39:37.136319+00:00
-- url     : https://prove2.me/submissions/5d063a3c-fa54-452d-8c52-b7740cc7f0c8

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

private theorem c4_B0c_sub_8_p0 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 33504654 35002974) (.lf 33504654 35002974)) (.lf 37454984 39245922)) (.lf 37381972 39154657)) (.lf 37200330 38936686)) (.spC (.lf 36410362 38146718) (.lf 36410362 38146718))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_8_p1 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35811097 37442211) (.spC (.lf 35653724 37302324) (.lf 35653724 37302324))) (.spC (.spC (.lf 35393738 36990456) (.lf 35393738 36990456)) (.spC (.lf 35118568 36715286) (.lf 35118568 36715286)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_8_p2 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 34872304 36452183) (.lf 34872304 36452183)) (.spC (.lf 34651701 36197641) (.lf 34651701 36197641))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_8_p3 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 34432168 35961336) (.lf 34432168 35961336)) (.spC (.lf 34214349 35743517) (.spT (.lf 30824784 30824784) (.lf 34164231 35693399)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_8_p4 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30721431 30721431) (.lf 34066105 35578400)) (.spT (.lf 30620819 30620819) (.lf 33983058 35478743))) (.spC (.spT (.lf 30522850 30522850) (.lf 33883563 35379312)) (.spT (.lf 30427430 30427430) (.lf 33784391 35280141)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_8_p5 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30334471 30334471) (.lf 33685603 35180966)) (.spT (.lf 30243888 30243888) (.lf 33619875 35082374))) (.spC (.spT (.lf 30155601 30155601) (.lf 33521603 35000582)) (.spT (.lf 30069531 30069531) (.lf 33456195 34935174)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_8 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 33504654 35002974) (.lf 33504654 35002974)) (.lf 37454984 39245922)) (.lf 37381972 39154657)) (.lf 37200330 38936686)) (.spC (.lf 36410362 38146718) (.lf 36410362 38146718))) (.spC (.spC (.lf 35811097 37442211) (.spC (.lf 35653724 37302324) (.lf 35653724 37302324))) (.spC (.spC (.lf 35393738 36990456) (.lf 35393738 36990456)) (.spC (.lf 35118568 36715286) (.lf 35118568 36715286))))) (.spC (.spC (.spC (.spC (.lf 34872304 36452183) (.lf 34872304 36452183)) (.spC (.lf 34651701 36197641) (.lf 34651701 36197641))) (.spC (.spC (.lf 34432168 35961336) (.lf 34432168 35961336)) (.spC (.lf 34214349 35743517) (.spT (.lf 30824784 30824784) (.lf 34164231 35693399))))) (.spC (.spC (.spC (.spT (.lf 30721431 30721431) (.lf 34066105 35578400)) (.spT (.lf 30620819 30620819) (.lf 33983058 35478743))) (.spC (.spT (.lf 30522850 30522850) (.lf 33883563 35379312)) (.spT (.lf 30427430 30427430) (.lf 33784391 35280141)))) (.spC (.spC (.spT (.lf 30334471 30334471) (.lf 33685603 35180966)) (.spT (.lf 30243888 30243888) (.lf 33619875 35082374))) (.spC (.spT (.lf 30155601 30155601) (.lf 33521603 35000582)) (.spT (.lf 30069531 30069531) (.lf 33456195 34935174))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) c4_B0c_sub_8_p0 c4_B0c_sub_8_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) c4_B0c_sub_8_p2 c4_B0c_sub_8_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) c4_B0c_sub_8_p4 c4_B0c_sub_8_p5)))

private theorem c4_B0c_sub_9_p0 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29985605 29985605) (.lf 33368910 34835077)) (.spT (.lf 29903753 29903753) (.lf 33303768 34753650))) (.spC (.spT (.lf 29823906 29823906) (.lf 33222658 34672539)) (.spT (.lf 29746000 29746000) (.lf 33157833 34607715)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_9_p1 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29669973 29669973) (.lf 33076912 34510547)) (.spT (.lf 29595766 29595766) (.lf 33012371 34446007))) (.spC (.spT (.lf 29523320 29523320) (.lf 32947957 34365489)) (.spT (.lf 29452583 29452583) (.lf 32883668 34301200)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_9_p2 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29383500 29383500) (.lf 32819949 34221447)) (.spT (.lf 29316022 29316022) (.lf 32755910 34157408))) (.spC (.spT (.lf 29250101 29250101) (.lf 32691996 34093494)) (.spT (.lf 29185690 29185690) (.lf 32628206 34029705)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_9_p3 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29122744 29122744) (.lf 32564611 33966086)) (.spT (.lf 29061221 29061221) (.lf 32516932 33902514))) (.spC (.spT (.lf 29001078 29001078) (.lf 32453523 33839082)) (.spT (.lf 28942278 28942278) (.lf 32406007 33775727)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_9_p4 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28884780 28884780) (.lf 32360113 33729868)) (.spT (.lf 28828548 28828548) (.lf 32296972 33666727))) (.spC (.spT (.lf 28773547 28773547) (.lf 32249754 33619509)) (.spT (.lf 28719743 28719743) (.lf 32202536 33572291)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_9_p5 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28667103 28667103) (.lf 32155379 33509380)) (.spT (.lf 28615594 28615594) (.lf 32108323 33462323))) (.spC (.spT (.lf 28565187 28565187) (.lf 32061342 33399680)) (.spT (.lf 28515852 28515852) (.lf 32014400 33352738)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_9_p6 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28467560 28467560) (.lf 31967478 33305999)) (.spT (.lf 28420283 28420283) (.lf 31920674 33259194))) (.spC (.spT (.lf 28373996 28373996) (.lf 31889547 33212473)) (.spT (.lf 28328672 28328672) (.lf 31842856 33165783)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_9_p7 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28284286 28284286) (.lf 31796408 33119365)) (.spT (.lf 28240815 28240815) (.lf 31765372 33088329))) (.spC (.spT (.lf 28198236 28198236) (.lf 31718879 33041836)) (.spT (.lf 28156525 28156525) (.lf 31687903 32995373)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_9 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 29985605 29985605) (.lf 33368910 34835077)) (.spT (.lf 29903753 29903753) (.lf 33303768 34753650))) (.spC (.spT (.lf 29823906 29823906) (.lf 33222658 34672539)) (.spT (.lf 29746000 29746000) (.lf 33157833 34607715)))) (.spC (.spC (.spT (.lf 29669973 29669973) (.lf 33076912 34510547)) (.spT (.lf 29595766 29595766) (.lf 33012371 34446007))) (.spC (.spT (.lf 29523320 29523320) (.lf 32947957 34365489)) (.spT (.lf 29452583 29452583) (.lf 32883668 34301200))))) (.spC (.spC (.spC (.spT (.lf 29383500 29383500) (.lf 32819949 34221447)) (.spT (.lf 29316022 29316022) (.lf 32755910 34157408))) (.spC (.spT (.lf 29250101 29250101) (.lf 32691996 34093494)) (.spT (.lf 29185690 29185690) (.lf 32628206 34029705)))) (.spC (.spC (.spT (.lf 29122744 29122744) (.lf 32564611 33966086)) (.spT (.lf 29061221 29061221) (.lf 32516932 33902514))) (.spC (.spT (.lf 29001078 29001078) (.lf 32453523 33839082)) (.spT (.lf 28942278 28942278) (.lf 32406007 33775727)))))) (.spC (.spC (.spC (.spC (.spT (.lf 28884780 28884780) (.lf 32360113 33729868)) (.spT (.lf 28828548 28828548) (.lf 32296972 33666727))) (.spC (.spT (.lf 28773547 28773547) (.lf 32249754 33619509)) (.spT (.lf 28719743 28719743) (.lf 32202536 33572291)))) (.spC (.spC (.spT (.lf 28667103 28667103) (.lf 32155379 33509380)) (.spT (.lf 28615594 28615594) (.lf 32108323 33462323))) (.spC (.spT (.lf 28565187 28565187) (.lf 32061342 33399680)) (.spT (.lf 28515852 28515852) (.lf 32014400 33352738))))) (.spC (.spC (.spC (.spT (.lf 28467560 28467560) (.lf 31967478 33305999)) (.spT (.lf 28420283 28420283) (.lf 31920674 33259194))) (.spC (.spT (.lf 28373996 28373996) (.lf 31889547 33212473)) (.spT (.lf 28328672 28328672) (.lf 31842856 33165783)))) (.spC (.spC (.spT (.lf 28284286 28284286) (.lf 31796408 33119365)) (.spT (.lf 28240815 28240815) (.lf 31765372 33088329))) (.spC (.spT (.lf 28198236 28198236) (.lf 31718879 33041836)) (.spT (.lf 28156525 28156525) (.lf 31687903 32995373))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) c4_B0c_sub_9_p0 c4_B0c_sub_9_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) c4_B0c_sub_9_p2 c4_B0c_sub_9_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) c4_B0c_sub_9_p4 c4_B0c_sub_9_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) c4_B0c_sub_9_p6 c4_B0c_sub_9_p7)))

private theorem c4_B0c_sub_10_p0 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 53131729 55863514) (.lf 53131729 55863514)) (.lf 60994272 64321704)) (.spT (.lf 54108586 54108586) (.lf 60608233 63935664))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_10_p1 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.lf 53738673 53738673) (.lf 60283659 63522524)) (.spT (.lf 53395030 53395030) (.lf 59931467 63170331))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_10_p2 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53075278 53075278) (.lf 59613488 62852208)) (.spT (.lf 52777316 52777316) (.lf 59381076 62532642))) (.spC (.spT (.lf 52499277 52499277) (.lf 59119882 62271547)) (.spT (.lf 52239497 52239497) (.lf 58889620 61983719)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_10_p3 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51996492 51996492) (.lf 58636965 61732169)) (.spT (.lf 51768930 51768930) (.lf 58465512 61503565))) (.spC (.spT (.lf 51555616 51555616) (.lf 58237631 61275879)) (.spT (.lf 51355470 51355470) (.lf 58067262 61077115)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_10_p4 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51167519 51167519) (.lf 57869157 60850780)) (.spT (.lf 50990880 50990880) (.lf 57728012 60709636))) (.spC (.spT (.lf 50824753 50824753) (.lf 57587418 60512748)) (.spT (.lf 50668409 50668409) (.lf 57446961 60372291)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_10_p5 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50521183 50521183) (.lf 57292202 60220557)) (.spT (.lf 50382470 50382470) (.lf 57180413 60108768))) (.spC (.spT (.lf 50251712 50251712) (.lf 57068841 59969248)) (.spT (.lf 50128402 50128402) (.lf 56957487 59830056)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_10_p6 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50012070 50012070) (.lf 56874161 59718932)) (.spT (.lf 49902286 49902286) (.lf 56763187 59607958))) (.spC (.spT (.lf 49798654 49798654) (.lf 56680118 59497187)) (.spT (.lf 49700806 49700806) (.lf 56597131 59414200)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_10_p7 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 49608405 49608405) (.lf 56543027 59332567)) (.spT (.lf 49521136 49521136) (.lf 56460282 59249821))) (.spC (.spT (.lf 49438709 49438709) (.lf 56377643 59167183)) (.spT (.lf 49360855 49360855) (.lf 56322587 59084599)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_10_p8 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 49287321 49287321) (.lf 56267477 59029488)) (.spT (.lf 49217874 49217874) (.lf 56212582 58947146))) (.spC (.spT (.lf 49152298 49152298) (.lf 56157727 58892318)) (.spT (.lf 49090389 49090389) (.lf 56102912 58837503)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_10 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 53131729 55863514) (.lf 53131729 55863514)) (.lf 60994272 64321704)) (.spT (.lf 54108586 54108586) (.lf 60608233 63935664))) (.spC (.spT (.lf 53738673 53738673) (.lf 60283659 63522524)) (.spT (.lf 53395030 53395030) (.lf 59931467 63170331)))) (.spC (.spC (.spT (.lf 53075278 53075278) (.lf 59613488 62852208)) (.spT (.lf 52777316 52777316) (.lf 59381076 62532642))) (.spC (.spT (.lf 52499277 52499277) (.lf 59119882 62271547)) (.spT (.lf 52239497 52239497) (.lf 58889620 61983719))))) (.spC (.spC (.spC (.spT (.lf 51996492 51996492) (.lf 58636965 61732169)) (.spT (.lf 51768930 51768930) (.lf 58465512 61503565))) (.spC (.spT (.lf 51555616 51555616) (.lf 58237631 61275879)) (.spT (.lf 51355470 51355470) (.lf 58067262 61077115)))) (.spC (.spC (.spT (.lf 51167519 51167519) (.lf 57869157 60850780)) (.spT (.lf 50990880 50990880) (.lf 57728012 60709636))) (.spC (.spT (.lf 50824753 50824753) (.lf 57587418 60512748)) (.spT (.lf 50668409 50668409) (.lf 57446961 60372291)))))) (.spC (.spC (.spC (.spC (.spT (.lf 50521183 50521183) (.lf 57292202 60220557)) (.spT (.lf 50382470 50382470) (.lf 57180413 60108768))) (.spC (.spT (.lf 50251712 50251712) (.lf 57068841 59969248)) (.spT (.lf 50128402 50128402) (.lf 56957487 59830056)))) (.spC (.spC (.spT (.lf 50012070 50012070) (.lf 56874161 59718932)) (.spT (.lf 49902286 49902286) (.lf 56763187 59607958))) (.spC (.spT (.lf 49798654 49798654) (.lf 56680118 59497187)) (.spT (.lf 49700806 49700806) (.lf 56597131 59414200))))) (.spC (.spC (.spC (.spT (.lf 49608405 49608405) (.lf 56543027 59332567)) (.spT (.lf 49521136 49521136) (.lf 56460282 59249821))) (.spC (.spT (.lf 49438709 49438709) (.lf 56377643 59167183)) (.spT (.lf 49360855 49360855) (.lf 56322587 59084599)))) (.spC (.spC (.spT (.lf 49287321 49287321) (.lf 56267477 59029488)) (.spT (.lf 49217874 49217874) (.lf 56212582 58947146))) (.spC (.spT (.lf 49152298 49152298) (.lf 56157727 58892318)) (.spT (.lf 49090389 49090389) (.lf 56102912 58837503))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) c4_B0c_sub_10_p0 c4_B0c_sub_10_p1) c4_B0c_sub_10_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) c4_B0c_sub_10_p3 c4_B0c_sub_10_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) c4_B0c_sub_10_p5 c4_B0c_sub_10_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) c4_B0c_sub_10_p7 c4_B0c_sub_10_p8)))

private theorem c4_B0c_sub_11_p0 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 92084836 97889771) (.lf 92084836 97889771)) (.spC (.lf 123200260 132369025) (.lf 123200260 132369025))) (.spT (.lf 94266622 94266622) (.lf 106961266 114343303))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_11_p1 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.lf 93672183 93672183) (.lf 106441121 113719567)) (.spT (.lf 93171269 93171269) (.lf 105974501 113149254))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_11_p2 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 92748481 92748481) (.lf 105615288 112738185)) (.spT (.lf 92391529 92391529) (.lf 105357564 112377372))) (.spC (.spT (.lf 92090491 92090491) (.lf 105101095 112069157)) (.spT (.lf 91837278 91837278) (.lf 104947213 111812688)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_11_p3 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 91625230 91625230) (.lf 104748430 111614723)) (.spT (.lf 91448816 91448816) (.lf 104646187 111410236))) (.spC (.spT (.lf 91303414 91303414) (.lf 104544018 111307992)) (.spT (.lf 91185127 91185127) (.lf 104492971 111205899)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_11_p4 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 91090651 91090651) (.lf 104442223 111104303)) (.spT (.lf 91017170 91017170) (.lf 104442223 111053306))) (.spC (.spT (.lf 90962267 90962267) (.lf 104442223 111002308)) (.spT (.lf 90923861 90923861) (.lf 104442223 111002308)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_11 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 92084836 97889771) (.lf 92084836 97889771)) (.spC (.lf 123200260 132369025) (.lf 123200260 132369025))) (.spT (.lf 94266622 94266622) (.lf 106961266 114343303))) (.spC (.spT (.lf 93672183 93672183) (.lf 106441121 113719567)) (.spT (.lf 93171269 93171269) (.lf 105974501 113149254)))) (.spC (.spC (.spT (.lf 92748481 92748481) (.lf 105615288 112738185)) (.spT (.lf 92391529 92391529) (.lf 105357564 112377372))) (.spC (.spT (.lf 92090491 92090491) (.lf 105101095 112069157)) (.spT (.lf 91837278 91837278) (.lf 104947213 111812688))))) (.spC (.spC (.spC (.spT (.lf 91625230 91625230) (.lf 104748430 111614723)) (.spT (.lf 91448816 91448816) (.lf 104646187 111410236))) (.spC (.spT (.lf 91303414 91303414) (.lf 104544018 111307992)) (.spT (.lf 91185127 91185127) (.lf 104492971 111205899)))) (.spC (.spC (.spT (.lf 91090651 91090651) (.lf 104442223 111104303)) (.spT (.lf 91017170 91017170) (.lf 104442223 111053306))) (.spC (.spT (.lf 90962267 90962267) (.lf 104442223 111002308)) (.spT (.lf 90923861 90923861) (.lf 104442223 111002308)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) c4_B0c_sub_11_p0 c4_B0c_sub_11_p1) c4_B0c_sub_11_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) c4_B0c_sub_11_p3 c4_B0c_sub_11_p4))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 33504654 35002974) (.lf 33504654 35002974)) (.lf 37454984 39245922)) (.lf 37381972 39154657)) (.lf 37200330 38936686)) (.spC (.lf 36410362 38146718) (.lf 36410362 38146718))) (.spC (.spC (.lf 35811097 37442211) (.spC (.lf 35653724 37302324) (.lf 35653724 37302324))) (.spC (.spC (.lf 35393738 36990456) (.lf 35393738 36990456)) (.spC (.lf 35118568 36715286) (.lf 35118568 36715286))))) (.spC (.spC (.spC (.spC (.lf 34872304 36452183) (.lf 34872304 36452183)) (.spC (.lf 34651701 36197641) (.lf 34651701 36197641))) (.spC (.spC (.lf 34432168 35961336) (.lf 34432168 35961336)) (.spC (.lf 34214349 35743517) (.spT (.lf 30824784 30824784) (.lf 34164231 35693399))))) (.spC (.spC (.spC (.spT (.lf 30721431 30721431) (.lf 34066105 35578400)) (.spT (.lf 30620819 30620819) (.lf 33983058 35478743))) (.spC (.spT (.lf 30522850 30522850) (.lf 33883563 35379312)) (.spT (.lf 30427430 30427430) (.lf 33784391 35280141)))) (.spC (.spC (.spT (.lf 30334471 30334471) (.lf 33685603 35180966)) (.spT (.lf 30243888 30243888) (.lf 33619875 35082374))) (.spC (.spT (.lf 30155601 30155601) (.lf 33521603 35000582)) (.spT (.lf 30069531 30069531) (.lf 33456195 34935174))))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 29985605 29985605) (.lf 33368910 34835077)) (.spT (.lf 29903753 29903753) (.lf 33303768 34753650))) (.spC (.spT (.lf 29823906 29823906) (.lf 33222658 34672539)) (.spT (.lf 29746000 29746000) (.lf 33157833 34607715)))) (.spC (.spC (.spT (.lf 29669973 29669973) (.lf 33076912 34510547)) (.spT (.lf 29595766 29595766) (.lf 33012371 34446007))) (.spC (.spT (.lf 29523320 29523320) (.lf 32947957 34365489)) (.spT (.lf 29452583 29452583) (.lf 32883668 34301200))))) (.spC (.spC (.spC (.spT (.lf 29383500 29383500) (.lf 32819949 34221447)) (.spT (.lf 29316022 29316022) (.lf 32755910 34157408))) (.spC (.spT (.lf 29250101 29250101) (.lf 32691996 34093494)) (.spT (.lf 29185690 29185690) (.lf 32628206 34029705)))) (.spC (.spC (.spT (.lf 29122744 29122744) (.lf 32564611 33966086)) (.spT (.lf 29061221 29061221) (.lf 32516932 33902514))) (.spC (.spT (.lf 29001078 29001078) (.lf 32453523 33839082)) (.spT (.lf 28942278 28942278) (.lf 32406007 33775727)))))) (.spC (.spC (.spC (.spC (.spT (.lf 28884780 28884780) (.lf 32360113 33729868)) (.spT (.lf 28828548 28828548) (.lf 32296972 33666727))) (.spC (.spT (.lf 28773547 28773547) (.lf 32249754 33619509)) (.spT (.lf 28719743 28719743) (.lf 32202536 33572291)))) (.spC (.spC (.spT (.lf 28667103 28667103) (.lf 32155379 33509380)) (.spT (.lf 28615594 28615594) (.lf 32108323 33462323))) (.spC (.spT (.lf 28565187 28565187) (.lf 32061342 33399680)) (.spT (.lf 28515852 28515852) (.lf 32014400 33352738))))) (.spC (.spC (.spC (.spT (.lf 28467560 28467560) (.lf 31967478 33305999)) (.spT (.lf 28420283 28420283) (.lf 31920674 33259194))) (.spC (.spT (.lf 28373996 28373996) (.lf 31889547 33212473)) (.spT (.lf 28328672 28328672) (.lf 31842856 33165783)))) (.spC (.spC (.spT (.lf 28284286 28284286) (.lf 31796408 33119365)) (.spT (.lf 28240815 28240815) (.lf 31765372 33088329))) (.spC (.spT (.lf 28198236 28198236) (.lf 31718879 33041836)) (.spT (.lf 28156525 28156525) (.lf 31687903 32995373))))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 53131729 55863514) (.lf 53131729 55863514)) (.lf 60994272 64321704)) (.spT (.lf 54108586 54108586) (.lf 60608233 63935664))) (.spC (.spT (.lf 53738673 53738673) (.lf 60283659 63522524)) (.spT (.lf 53395030 53395030) (.lf 59931467 63170331)))) (.spC (.spC (.spT (.lf 53075278 53075278) (.lf 59613488 62852208)) (.spT (.lf 52777316 52777316) (.lf 59381076 62532642))) (.spC (.spT (.lf 52499277 52499277) (.lf 59119882 62271547)) (.spT (.lf 52239497 52239497) (.lf 58889620 61983719))))) (.spC (.spC (.spC (.spT (.lf 51996492 51996492) (.lf 58636965 61732169)) (.spT (.lf 51768930 51768930) (.lf 58465512 61503565))) (.spC (.spT (.lf 51555616 51555616) (.lf 58237631 61275879)) (.spT (.lf 51355470 51355470) (.lf 58067262 61077115)))) (.spC (.spC (.spT (.lf 51167519 51167519) (.lf 57869157 60850780)) (.spT (.lf 50990880 50990880) (.lf 57728012 60709636))) (.spC (.spT (.lf 50824753 50824753) (.lf 57587418 60512748)) (.spT (.lf 50668409 50668409) (.lf 57446961 60372291)))))) (.spC (.spC (.spC (.spC (.spT (.lf 50521183 50521183) (.lf 57292202 60220557)) (.spT (.lf 50382470 50382470) (.lf 57180413 60108768))) (.spC (.spT (.lf 50251712 50251712) (.lf 57068841 59969248)) (.spT (.lf 50128402 50128402) (.lf 56957487 59830056)))) (.spC (.spC (.spT (.lf 50012070 50012070) (.lf 56874161 59718932)) (.spT (.lf 49902286 49902286) (.lf 56763187 59607958))) (.spC (.spT (.lf 49798654 49798654) (.lf 56680118 59497187)) (.spT (.lf 49700806 49700806) (.lf 56597131 59414200))))) (.spC (.spC (.spC (.spT (.lf 49608405 49608405) (.lf 56543027 59332567)) (.spT (.lf 49521136 49521136) (.lf 56460282 59249821))) (.spC (.spT (.lf 49438709 49438709) (.lf 56377643 59167183)) (.spT (.lf 49360855 49360855) (.lf 56322587 59084599)))) (.spC (.spC (.spT (.lf 49287321 49287321) (.lf 56267477 59029488)) (.spT (.lf 49217874 49217874) (.lf 56212582 58947146))) (.spC (.spT (.lf 49152298 49152298) (.lf 56157727 58892318)) (.spT (.lf 49090389 49090389) (.lf 56102912 58837503))))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 92084836 97889771) (.lf 92084836 97889771)) (.spC (.lf 123200260 132369025) (.lf 123200260 132369025))) (.spT (.lf 94266622 94266622) (.lf 106961266 114343303))) (.spC (.spT (.lf 93672183 93672183) (.lf 106441121 113719567)) (.spT (.lf 93171269 93171269) (.lf 105974501 113149254)))) (.spC (.spC (.spT (.lf 92748481 92748481) (.lf 105615288 112738185)) (.spT (.lf 92391529 92391529) (.lf 105357564 112377372))) (.spC (.spT (.lf 92090491 92090491) (.lf 105101095 112069157)) (.spT (.lf 91837278 91837278) (.lf 104947213 111812688))))) (.spC (.spC (.spC (.spT (.lf 91625230 91625230) (.lf 104748430 111614723)) (.spT (.lf 91448816 91448816) (.lf 104646187 111410236))) (.spC (.spT (.lf 91303414 91303414) (.lf 104544018 111307992)) (.spT (.lf 91185127 91185127) (.lf 104492971 111205899)))) (.spC (.spC (.spT (.lf 91090651 91090651) (.lf 104442223 111104303)) (.spT (.lf 91017170 91017170) (.lf 104442223 111053306))) (.spC (.spT (.lf 90962267 90962267) (.lf 104442223 111002308)) (.spT (.lf 90923861 90923861) (.lf 104442223 111002308)))))) = true) :=
  ⟨c4_B0c_sub_8, c4_B0c_sub_9, c4_B0c_sub_10, c4_B0c_sub_11⟩
