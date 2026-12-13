-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P03_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:39:37.05255+00:00
-- url     : https://prove2.me/submissions/b825f309-53c9-4561-99ff-f144770b647e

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
import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

private theorem c4_B3_sub_65_p0 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10426440 10426440) (.lf 10702477 12458587)) (.spT (.lf 10413396 10413396) (.lf 10692025 12442909))) (.lf 17048110 17048110)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_65_p1 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10400404 10400404) (.lf 10681604 12430733)) (.spT (.lf 10387464 10387464) (.lf 10671168 12415078))) (.lf 17020971 17020971)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_65_p2 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22350669 22350669) (.lf 22750138 26518819)) (.spT (.lf 22322605 22322605) (.lf 22727921 26474385))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_65_p3 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10374576 10374576) (.lf 10660760 12398975)) (.spT (.lf 10361740 10361740) (.lf 10650339 12383343))) (.lf 16994084 16994084)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_65_p4 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10348954 10348954) (.lf 10639958 12368539)) (.spT (.lf 10336220 10336220) (.lf 10624357 12352938))) (.lf 16967448 16967448)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_65_p5 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22294830 22294830) (.lf 22705758 26446234)) (.spT (.lf 22267342 22267342) (.lf 22683595 26412990))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_65_p6 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10323536 10323536) (.lf 10614022 12340779)) (.spT (.lf 10310902 10310902) (.lf 10603637 12325200))) (.lf 16941059 16941059)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_65_p7 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10298318 10298318) (.lf 10593292 12309270)) (.spT (.lf 10285784 10285784) (.lf 10582926 12298904))) (.lf 16914915 16914915)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_65_p8 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22240136 22240136) (.lf 22661486 26380243)) (.spT (.lf 22213210 22213210) (.lf 22639378 26347080))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_65_p9 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10273300 10273300) (.lf 10572665 12284189)) (.spT (.lf 10260865 10260865) (.lf 10562319 12263499))) (.lf 16889012 16889012)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_65_p10 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10248478 10248478) (.lf 10552984 12256969)) (.spT (.lf 10236140 10236140) (.lf 10542699 12241540))) (.lf 16863348 16863348)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_65_p11 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22186561 22186561) (.lf 22609431 26311106)) (.spT (.lf 22160184 22160184) (.lf 22609431 26288983))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_65 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10426440 10426440) (.lf 10702477 12458587)) (.spT (.lf 10413396 10413396) (.lf 10692025 12442909))) (.lf 17048110 17048110)) (.spT (.spC (.spT (.lf 10400404 10400404) (.lf 10681604 12430733)) (.spT (.lf 10387464 10387464) (.lf 10671168 12415078))) (.lf 17020971 17020971))) (.spC (.spT (.lf 22350669 22350669) (.lf 22750138 26518819)) (.spT (.lf 22322605 22322605) (.lf 22727921 26474385)))) (.spT (.spC (.spT (.spC (.spT (.lf 10374576 10374576) (.lf 10660760 12398975)) (.spT (.lf 10361740 10361740) (.lf 10650339 12383343))) (.lf 16994084 16994084)) (.spT (.spC (.spT (.lf 10348954 10348954) (.lf 10639958 12368539)) (.spT (.lf 10336220 10336220) (.lf 10624357 12352938))) (.lf 16967448 16967448))) (.spC (.spT (.lf 22294830 22294830) (.lf 22705758 26446234)) (.spT (.lf 22267342 22267342) (.lf 22683595 26412990))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10323536 10323536) (.lf 10614022 12340779)) (.spT (.lf 10310902 10310902) (.lf 10603637 12325200))) (.lf 16941059 16941059)) (.spT (.spC (.spT (.lf 10298318 10298318) (.lf 10593292 12309270)) (.spT (.lf 10285784 10285784) (.lf 10582926 12298904))) (.lf 16914915 16914915))) (.spC (.spT (.lf 22240136 22240136) (.lf 22661486 26380243)) (.spT (.lf 22213210 22213210) (.lf 22639378 26347080)))) (.spT (.spC (.spT (.spC (.spT (.lf 10273300 10273300) (.lf 10572665 12284189)) (.spT (.lf 10260865 10260865) (.lf 10562319 12263499))) (.lf 16889012 16889012)) (.spT (.spC (.spT (.lf 10248478 10248478) (.lf 10552984 12256969)) (.spT (.lf 10236140 10236140) (.lf 10542699 12241540))) (.lf 16863348 16863348))) (.spC (.spT (.lf 22186561 22186561) (.lf 22609431 26311106)) (.spT (.lf 22160184 22160184) (.lf 22609431 26288983)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩) (by decide +kernel) c4_B3_sub_65_p0 c4_B3_sub_65_p1) c4_B3_sub_65_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩) (by decide +kernel) c4_B3_sub_65_p3 c4_B3_sub_65_p4) c4_B3_sub_65_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩) (by decide +kernel) c4_B3_sub_65_p6 c4_B3_sub_65_p7) c4_B3_sub_65_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩) (by decide +kernel) c4_B3_sub_65_p9 c4_B3_sub_65_p10) c4_B3_sub_65_p11)))

private theorem c4_B3_sub_66_p0 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44484547 44484547) (.lf 45627866 54297760)) (.spT (.lf 44329467 44329467) (.lf 45494321 54075185))) (.spT (.lf 44101631 44101631) (.lf 45272958 53765312))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_66_p1 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 43806484 43806484) (.lf 45008457 53434686)) (.spT (.lf 43520813 43520813) (.lf 44745506 53062172))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_66_p2 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43244211 43244211) (.lf 44439367 52756833)) (.spT (.lf 42976295 42976295) (.lf 44136764 52411002))) (.spC (.spT (.lf 42716704 42716704) (.lf 43878901 52153139)) (.spT (.lf 42465097 42465097) (.lf 43622550 51896787)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_66_p3 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42221150 42221150) (.lf 43374607 51651164)) (.spT (.lf 41984559 41984559) (.lf 43036733 51271056))) (.spC (.spT (.lf 41755033 41755033) (.lf 42827161 51061730)) (.spT (.lf 41532299 41532299) (.lf 42576953 50811522)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_66_p4 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41316097 41316097) (.lf 42288657 50483021)) (.spT (.lf 41106179 41106179) (.lf 42041596 50235959))) (.spC (.spT (.lf 40902312 40902312) (.lf 41835711 50030075)) (.spT (.lf 40704273 40704273) (.lf 41631833 49826197)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_66_p5 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40511849 40511849) (.lf 41408566 49598236)) (.spT (.lf 40324839 40324839) (.lf 41206770 49396439))) (.spC (.spT (.lf 40143052 40143052) (.lf 41025977 49215647)) (.spT (.lf 39966304 39966304) (.lf 40806266 48995936)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_66_p6 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39794421 39794421) (.lf 40647751 48837071)) (.spT (.lf 39627236 39627236) (.lf 40449855 48639175))) (.spC (.spT (.lf 39464592 39464592) (.lf 40331657 48442011)) (.spT (.lf 39306336 39306336) (.lf 40194073 48225808)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_66_p7 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39152324 39152324) (.lf 40059756 48051383)) (.spT (.lf 39002417 39002417) (.lf 39922966 47836428))) (.spC (.spT (.lf 38856484 38856484) (.lf 39825792 47661279)) (.spT (.lf 38714396 38714396) (.lf 39689934 47467196)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_66_p8 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38576034 38576034) (.lf 39554525 47273901)) (.spT (.lf 38441281 38441281) (.lf 39458051 47119542))) (.spC (.spT (.lf 38310026 38310026) (.lf 39361802 46965521)) (.spT (.lf 38182162 38182162) (.lf 39246709 46773699)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_66 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 44484547 44484547) (.lf 45627866 54297760)) (.spT (.lf 44329467 44329467) (.lf 45494321 54075185))) (.spT (.lf 44101631 44101631) (.lf 45272958 53765312))) (.spC (.spT (.lf 43806484 43806484) (.lf 45008457 53434686)) (.spT (.lf 43520813 43520813) (.lf 44745506 53062172)))) (.spC (.spC (.spT (.lf 43244211 43244211) (.lf 44439367 52756833)) (.spT (.lf 42976295 42976295) (.lf 44136764 52411002))) (.spC (.spT (.lf 42716704 42716704) (.lf 43878901 52153139)) (.spT (.lf 42465097 42465097) (.lf 43622550 51896787))))) (.spC (.spC (.spC (.spT (.lf 42221150 42221150) (.lf 43374607 51651164)) (.spT (.lf 41984559 41984559) (.lf 43036733 51271056))) (.spC (.spT (.lf 41755033 41755033) (.lf 42827161 51061730)) (.spT (.lf 41532299 41532299) (.lf 42576953 50811522)))) (.spC (.spC (.spT (.lf 41316097 41316097) (.lf 42288657 50483021)) (.spT (.lf 41106179 41106179) (.lf 42041596 50235959))) (.spC (.spT (.lf 40902312 40902312) (.lf 41835711 50030075)) (.spT (.lf 40704273 40704273) (.lf 41631833 49826197)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40511849 40511849) (.lf 41408566 49598236)) (.spT (.lf 40324839 40324839) (.lf 41206770 49396439))) (.spC (.spT (.lf 40143052 40143052) (.lf 41025977 49215647)) (.spT (.lf 39966304 39966304) (.lf 40806266 48995936)))) (.spC (.spC (.spT (.lf 39794421 39794421) (.lf 40647751 48837071)) (.spT (.lf 39627236 39627236) (.lf 40449855 48639175))) (.spC (.spT (.lf 39464592 39464592) (.lf 40331657 48442011)) (.spT (.lf 39306336 39306336) (.lf 40194073 48225808))))) (.spC (.spC (.spC (.spT (.lf 39152324 39152324) (.lf 40059756 48051383)) (.spT (.lf 39002417 39002417) (.lf 39922966 47836428))) (.spC (.spT (.lf 38856484 38856484) (.lf 39825792 47661279)) (.spT (.lf 38714396 38714396) (.lf 39689934 47467196)))) (.spC (.spC (.spT (.lf 38576034 38576034) (.lf 39554525 47273901)) (.spT (.lf 38441281 38441281) (.lf 39458051 47119542))) (.spC (.spT (.lf 38310026 38310026) (.lf 39361802 46965521)) (.spT (.lf 38182162 38182162) (.lf 39246709 46773699))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) c4_B3_sub_66_p0 c4_B3_sub_66_p1) c4_B3_sub_66_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) c4_B3_sub_66_p3 c4_B3_sub_66_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) c4_B3_sub_66_p5 c4_B3_sub_66_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) c4_B3_sub_66_p7 c4_B3_sub_66_p8)))

private theorem c4_B3_sub_67_p0 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38057586 38057586) (.lf 39120983 46606962)) (.spT (.lf 37936201 37936201) (.lf 39044650 46454295))) (.spC (.spT (.lf 37817913 37817913) (.lf 38930521 46302148)) (.spT (.lf 37702631 37702631) (.lf 38854559 46188205)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_67_p1 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37590267 37590267) (.lf 38741721 46000142)) (.spT (.lf 37480740 37480740) (.lf 38666128 45886752))) (.spC (.spT (.lf 37373967 37373967) (.lf 38552921 45735786)) (.spT (.lf 37269873 37269873) (.lf 38477696 45604142)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_67_p2 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37168382 37168382) (.lf 38402755 45454848)) (.spT (.lf 37069424 37069424) (.lf 38327823 45342450))) (.spC (.spT (.lf 36972928 36972928) (.lf 38253037 45211611)) (.spT (.lf 36878830 36878830) (.lf 38178397 45080991)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_67_p3 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36787064 36787064) (.lf 38103901 44987798)) (.spT (.lf 36697570 36697570) (.lf 38029552 44876274))) (.spC (.spT (.lf 36610288 36610288) (.lf 37955348 44727866)) (.spT (.lf 36525161 36525161) (.lf 37881289 44635292)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_67_p4 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36442133 36442133) (.lf 37828048 44530115)) (.spT (.lf 36361151 36361151) (.lf 37772663 44437807))) (.spC (.spT (.lf 36282164 36282164) (.lf 37698960 44327180)) (.spT (.lf 36205121 36205121) (.lf 37643790 44216842)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_67_p5 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36129976 36129976) (.lf 37588943 44125304)) (.spT (.lf 36056680 36056680) (.lf 37533935 44015288))) (.spC (.spT (.lf 35985190 35985190) (.lf 37460644 43923679)) (.spT (.lf 35915462 35915462) (.lf 37405797 43832267)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_67_p6 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35847454 35847454) (.lf 37369693 43741813)) (.spT (.lf 35781125 35781125) (.lf 37333235 43668896))) (.spC (.spT (.lf 35716437 35716437) (.lf 37260318 43577768)) (.spT (.lf 35653351 35653351) (.lf 37223967 43486890)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_67_p7 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35591830 35591830) (.lf 37169439 43395975)) (.spT (.lf 35531839 35531839) (.lf 37115018 43323414))) (.spC (.spT (.lf 35473343 35473343) (.lf 37078738 43232783)) (.spT (.lf 35416309 35416309) (.lf 37042563 43178521)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_67 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38057586 38057586) (.lf 39120983 46606962)) (.spT (.lf 37936201 37936201) (.lf 39044650 46454295))) (.spC (.spT (.lf 37817913 37817913) (.lf 38930521 46302148)) (.spT (.lf 37702631 37702631) (.lf 38854559 46188205)))) (.spC (.spC (.spT (.lf 37590267 37590267) (.lf 38741721 46000142)) (.spT (.lf 37480740 37480740) (.lf 38666128 45886752))) (.spC (.spT (.lf 37373967 37373967) (.lf 38552921 45735786)) (.spT (.lf 37269873 37269873) (.lf 38477696 45604142))))) (.spC (.spC (.spC (.spT (.lf 37168382 37168382) (.lf 38402755 45454848)) (.spT (.lf 37069424 37069424) (.lf 38327823 45342450))) (.spC (.spT (.lf 36972928 36972928) (.lf 38253037 45211611)) (.spT (.lf 36878830 36878830) (.lf 38178397 45080991)))) (.spC (.spC (.spT (.lf 36787064 36787064) (.lf 38103901 44987798)) (.spT (.lf 36697570 36697570) (.lf 38029552 44876274))) (.spC (.spT (.lf 36610288 36610288) (.lf 37955348 44727866)) (.spT (.lf 36525161 36525161) (.lf 37881289 44635292)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36442133 36442133) (.lf 37828048 44530115)) (.spT (.lf 36361151 36361151) (.lf 37772663 44437807))) (.spC (.spT (.lf 36282164 36282164) (.lf 37698960 44327180)) (.spT (.lf 36205121 36205121) (.lf 37643790 44216842)))) (.spC (.spC (.spT (.lf 36129976 36129976) (.lf 37588943 44125304)) (.spT (.lf 36056680 36056680) (.lf 37533935 44015288))) (.spC (.spT (.lf 35985190 35985190) (.lf 37460644 43923679)) (.spT (.lf 35915462 35915462) (.lf 37405797 43832267))))) (.spC (.spC (.spC (.spT (.lf 35847454 35847454) (.lf 37369693 43741813)) (.spT (.lf 35781125 35781125) (.lf 37333235 43668896))) (.spC (.spT (.lf 35716437 35716437) (.lf 37260318 43577768)) (.spT (.lf 35653351 35653351) (.lf 37223967 43486890)))) (.spC (.spC (.spT (.lf 35591830 35591830) (.lf 37169439 43395975)) (.spT (.lf 35531839 35531839) (.lf 37115018 43323414))) (.spC (.spT (.lf 35473343 35473343) (.lf 37078738 43232783)) (.spT (.lf 35416309 35416309) (.lf 37042563 43178521))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) c4_B3_sub_67_p0 c4_B3_sub_67_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) c4_B3_sub_67_p2 c4_B3_sub_67_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) c4_B3_sub_67_p4 c4_B3_sub_67_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) c4_B3_sub_67_p6 c4_B3_sub_67_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10426440 10426440) (.lf 10702477 12458587)) (.spT (.lf 10413396 10413396) (.lf 10692025 12442909))) (.lf 17048110 17048110)) (.spT (.spC (.spT (.lf 10400404 10400404) (.lf 10681604 12430733)) (.spT (.lf 10387464 10387464) (.lf 10671168 12415078))) (.lf 17020971 17020971))) (.spC (.spT (.lf 22350669 22350669) (.lf 22750138 26518819)) (.spT (.lf 22322605 22322605) (.lf 22727921 26474385)))) (.spT (.spC (.spT (.spC (.spT (.lf 10374576 10374576) (.lf 10660760 12398975)) (.spT (.lf 10361740 10361740) (.lf 10650339 12383343))) (.lf 16994084 16994084)) (.spT (.spC (.spT (.lf 10348954 10348954) (.lf 10639958 12368539)) (.spT (.lf 10336220 10336220) (.lf 10624357 12352938))) (.lf 16967448 16967448))) (.spC (.spT (.lf 22294830 22294830) (.lf 22705758 26446234)) (.spT (.lf 22267342 22267342) (.lf 22683595 26412990))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10323536 10323536) (.lf 10614022 12340779)) (.spT (.lf 10310902 10310902) (.lf 10603637 12325200))) (.lf 16941059 16941059)) (.spT (.spC (.spT (.lf 10298318 10298318) (.lf 10593292 12309270)) (.spT (.lf 10285784 10285784) (.lf 10582926 12298904))) (.lf 16914915 16914915))) (.spC (.spT (.lf 22240136 22240136) (.lf 22661486 26380243)) (.spT (.lf 22213210 22213210) (.lf 22639378 26347080)))) (.spT (.spC (.spT (.spC (.spT (.lf 10273300 10273300) (.lf 10572665 12284189)) (.spT (.lf 10260865 10260865) (.lf 10562319 12263499))) (.lf 16889012 16889012)) (.spT (.spC (.spT (.lf 10248478 10248478) (.lf 10552984 12256969)) (.spT (.lf 10236140 10236140) (.lf 10542699 12241540))) (.lf 16863348 16863348))) (.spC (.spT (.lf 22186561 22186561) (.lf 22609431 26311106)) (.spT (.lf 22160184 22160184) (.lf 22609431 26288983)))))) = true) ∧
    (evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 44484547 44484547) (.lf 45627866 54297760)) (.spT (.lf 44329467 44329467) (.lf 45494321 54075185))) (.spT (.lf 44101631 44101631) (.lf 45272958 53765312))) (.spC (.spT (.lf 43806484 43806484) (.lf 45008457 53434686)) (.spT (.lf 43520813 43520813) (.lf 44745506 53062172)))) (.spC (.spC (.spT (.lf 43244211 43244211) (.lf 44439367 52756833)) (.spT (.lf 42976295 42976295) (.lf 44136764 52411002))) (.spC (.spT (.lf 42716704 42716704) (.lf 43878901 52153139)) (.spT (.lf 42465097 42465097) (.lf 43622550 51896787))))) (.spC (.spC (.spC (.spT (.lf 42221150 42221150) (.lf 43374607 51651164)) (.spT (.lf 41984559 41984559) (.lf 43036733 51271056))) (.spC (.spT (.lf 41755033 41755033) (.lf 42827161 51061730)) (.spT (.lf 41532299 41532299) (.lf 42576953 50811522)))) (.spC (.spC (.spT (.lf 41316097 41316097) (.lf 42288657 50483021)) (.spT (.lf 41106179 41106179) (.lf 42041596 50235959))) (.spC (.spT (.lf 40902312 40902312) (.lf 41835711 50030075)) (.spT (.lf 40704273 40704273) (.lf 41631833 49826197)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40511849 40511849) (.lf 41408566 49598236)) (.spT (.lf 40324839 40324839) (.lf 41206770 49396439))) (.spC (.spT (.lf 40143052 40143052) (.lf 41025977 49215647)) (.spT (.lf 39966304 39966304) (.lf 40806266 48995936)))) (.spC (.spC (.spT (.lf 39794421 39794421) (.lf 40647751 48837071)) (.spT (.lf 39627236 39627236) (.lf 40449855 48639175))) (.spC (.spT (.lf 39464592 39464592) (.lf 40331657 48442011)) (.spT (.lf 39306336 39306336) (.lf 40194073 48225808))))) (.spC (.spC (.spC (.spT (.lf 39152324 39152324) (.lf 40059756 48051383)) (.spT (.lf 39002417 39002417) (.lf 39922966 47836428))) (.spC (.spT (.lf 38856484 38856484) (.lf 39825792 47661279)) (.spT (.lf 38714396 38714396) (.lf 39689934 47467196)))) (.spC (.spC (.spT (.lf 38576034 38576034) (.lf 39554525 47273901)) (.spT (.lf 38441281 38441281) (.lf 39458051 47119542))) (.spC (.spT (.lf 38310026 38310026) (.lf 39361802 46965521)) (.spT (.lf 38182162 38182162) (.lf 39246709 46773699))))))) = true) ∧
    (evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38057586 38057586) (.lf 39120983 46606962)) (.spT (.lf 37936201 37936201) (.lf 39044650 46454295))) (.spC (.spT (.lf 37817913 37817913) (.lf 38930521 46302148)) (.spT (.lf 37702631 37702631) (.lf 38854559 46188205)))) (.spC (.spC (.spT (.lf 37590267 37590267) (.lf 38741721 46000142)) (.spT (.lf 37480740 37480740) (.lf 38666128 45886752))) (.spC (.spT (.lf 37373967 37373967) (.lf 38552921 45735786)) (.spT (.lf 37269873 37269873) (.lf 38477696 45604142))))) (.spC (.spC (.spC (.spT (.lf 37168382 37168382) (.lf 38402755 45454848)) (.spT (.lf 37069424 37069424) (.lf 38327823 45342450))) (.spC (.spT (.lf 36972928 36972928) (.lf 38253037 45211611)) (.spT (.lf 36878830 36878830) (.lf 38178397 45080991)))) (.spC (.spC (.spT (.lf 36787064 36787064) (.lf 38103901 44987798)) (.spT (.lf 36697570 36697570) (.lf 38029552 44876274))) (.spC (.spT (.lf 36610288 36610288) (.lf 37955348 44727866)) (.spT (.lf 36525161 36525161) (.lf 37881289 44635292)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36442133 36442133) (.lf 37828048 44530115)) (.spT (.lf 36361151 36361151) (.lf 37772663 44437807))) (.spC (.spT (.lf 36282164 36282164) (.lf 37698960 44327180)) (.spT (.lf 36205121 36205121) (.lf 37643790 44216842)))) (.spC (.spC (.spT (.lf 36129976 36129976) (.lf 37588943 44125304)) (.spT (.lf 36056680 36056680) (.lf 37533935 44015288))) (.spC (.spT (.lf 35985190 35985190) (.lf 37460644 43923679)) (.spT (.lf 35915462 35915462) (.lf 37405797 43832267))))) (.spC (.spC (.spC (.spT (.lf 35847454 35847454) (.lf 37369693 43741813)) (.spT (.lf 35781125 35781125) (.lf 37333235 43668896))) (.spC (.spT (.lf 35716437 35716437) (.lf 37260318 43577768)) (.spT (.lf 35653351 35653351) (.lf 37223967 43486890)))) (.spC (.spC (.spT (.lf 35591830 35591830) (.lf 37169439 43395975)) (.spT (.lf 35531839 35531839) (.lf 37115018 43323414))) (.spC (.spT (.lf 35473343 35473343) (.lf 37078738 43232783)) (.spT (.lf 35416309 35416309) (.lf 37042563 43178521))))))) = true) :=
  ⟨c4_B3_sub_65, c4_B3_sub_66, c4_B3_sub_67⟩
