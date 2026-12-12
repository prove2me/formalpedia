-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P12_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:34:42.049993+00:00
-- url     : https://prove2.me/submissions/32127932-9433-4c19-b079-fa84c774e268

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_180_p0 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227550827983376865129601695744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15245021 15245021) (.lf 16533089 16613526)) (.spT (.lf 15231362 15231362) (.lf 16516928 16605445))) (.lf 21876438 21876438)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_180_p1 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227550827983376865129601695744, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15217768 15217768) (.lf 16500826 16590633)) (.spT (.lf 15204237 15204237) (.lf 16492757 16574495))) (.lf 21856369 21856369)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_180_p2 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27187042 27187042) (.lf 32497646 32497646)) (.spT (.lf 27172670 27172670) (.lf 29739502 29928656))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_180_p3 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227705570488287537663964086272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15190769 15190769) (.lf 16479603 16566561)) (.spT (.lf 15177364 15177364) (.lf 16471560 16550475))) (.lf 21836587 21836587)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_180_p4 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227705570488287537663964086272, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15164022 15164022) (.lf 16455474 16537274)) (.spT (.lf 15150742 15150742) (.lf 16439405 16521204))) (.lf 21817090 21817090)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_180_p5 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27158611 27158611) (.lf 29724994 29914079)) (.spT (.lf 27144862 27144862) (.lf 29710487 29899572))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_180_p6 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227860312993198210198326476800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15137524 15137524) (.lf 16431397 16513272)) (.spT (.lf 15124368 15124368) (.lf 16415351 16497226))) (.lf 21797873 21797873)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_180_p7 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227860312993198210198326476800, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15111273 15111273) (.lf 16404730 16489207)) (.spT (.lf 15098240 15098240) (.lf 16388717 16473194))) (.lf 21778936 21778936)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_180_p8 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27131421 27131421) (.lf 29700126 29889130)) (.spT (.lf 27118286 27118286) (.lf 29700126 29874621))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_180_p9 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228015055498108882732688867328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15085267 15085267) (.lf 16379840 16464350)) (.spT (.lf 15072354 15072354) (.lf 16363844 16448354))) (.lf 21760275 21760275)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_180_p10 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228015055498108882732688867328, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15059502 15059502) (.lf 16355858 16440395)) (.spT (.lf 15046710 15046710) (.lf 16339885 16424422))) (.lf 21741888 21741888)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_180_p11 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27105452 27105452) (.lf 29685631 29860093)) (.spT (.lf 27092919 27092919) (.lf 29685631 29860093))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_180 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15245021 15245021) (.lf 16533089 16613526)) (.spT (.lf 15231362 15231362) (.lf 16516928 16605445))) (.lf 21876438 21876438)) (.spT (.spC (.spT (.lf 15217768 15217768) (.lf 16500826 16590633)) (.spT (.lf 15204237 15204237) (.lf 16492757 16574495))) (.lf 21856369 21856369))) (.spC (.spT (.lf 27187042 27187042) (.lf 32497646 32497646)) (.spT (.lf 27172670 27172670) (.lf 29739502 29928656)))) (.spT (.spC (.spT (.spC (.spT (.lf 15190769 15190769) (.lf 16479603 16566561)) (.spT (.lf 15177364 15177364) (.lf 16471560 16550475))) (.lf 21836587 21836587)) (.spT (.spC (.spT (.lf 15164022 15164022) (.lf 16455474 16537274)) (.spT (.lf 15150742 15150742) (.lf 16439405 16521204))) (.lf 21817090 21817090))) (.spC (.spT (.lf 27158611 27158611) (.lf 29724994 29914079)) (.spT (.lf 27144862 27144862) (.lf 29710487 29899572))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15137524 15137524) (.lf 16431397 16513272)) (.spT (.lf 15124368 15124368) (.lf 16415351 16497226))) (.lf 21797873 21797873)) (.spT (.spC (.spT (.lf 15111273 15111273) (.lf 16404730 16489207)) (.spT (.lf 15098240 15098240) (.lf 16388717 16473194))) (.lf 21778936 21778936))) (.spC (.spT (.lf 27131421 27131421) (.lf 29700126 29889130)) (.spT (.lf 27118286 27118286) (.lf 29700126 29874621)))) (.spT (.spC (.spT (.spC (.spT (.lf 15085267 15085267) (.lf 16379840 16464350)) (.spT (.lf 15072354 15072354) (.lf 16363844 16448354))) (.lf 21760275 21760275)) (.spT (.spC (.spT (.lf 15059502 15059502) (.lf 16355858 16440395)) (.spT (.lf 15046710 15046710) (.lf 16339885 16424422))) (.lf 21741888 21741888))) (.spC (.spT (.lf 27105452 27105452) (.lf 29685631 29860093)) (.spT (.lf 27092919 27092919) (.lf 29685631 29860093)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227550827983376865129601695744, 0, true⟩) (by decide +kernel) c4_B0a_sub_180_p0 c4_B0a_sub_180_p1) c4_B0a_sub_180_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227705570488287537663964086272, 0, true⟩) (by decide +kernel) c4_B0a_sub_180_p3 c4_B0a_sub_180_p4) c4_B0a_sub_180_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227860312993198210198326476800, 0, true⟩) (by decide +kernel) c4_B0a_sub_180_p6 c4_B0a_sub_180_p7) c4_B0a_sub_180_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228015055498108882732688867328, 0, true⟩) (by decide +kernel) c4_B0a_sub_180_p9 c4_B0a_sub_180_p10) c4_B0a_sub_180_p11)))

private theorem c4_B0a_sub_181_p0 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228169798003019555267051257856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15033977 15033977) (.lf 16336204 16411446)) (.spT (.lf 15021303 15021303) (.lf 16320266 16403477))) (.lf 21723771 21723771)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_181_p1 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228169798003019555267051257856, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15008689 15008689) (.lf 16304360 16388903)) (.spT (.lf 14996133 14996133) (.lf 16296399 16380942))) (.lf 21705924 21705924)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_181_p2 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27080682 27080682) (.lf 29675096 29845474)) (.spT (.lf 27068740 27068740) (.lf 29660599 29830977))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_181_p3 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228324540507930227801413648384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14983635 14983635) (.lf 16288445 16367881)) (.spT (.lf 14971196 14971196) (.lf 16272539 16351974))) (.lf 21688343 21688343)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_181_p4 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228324540507930227801413648384, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14958814 14958814) (.lf 16264608 16344065)) (.spT (.lf 14946490 14946490) (.lf 16248717 16328174))) (.lf 21671025 21671025)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_181_p5 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27057090 27057090) (.lf 29646131 29823102)) (.spT (.lf 27045730 27045730) (.lf 29646131 29823102))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_181_p6 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228479283012840900335776038912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14934223 14934223) (.lf 16242334 16319165)) (.spT (.lf 14922014 14922014) (.lf 16226488 16303318))) (.lf 21653970 21653970)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_181_p7 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228479283012840900335776038912, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14909860 14909860) (.lf 16218611 16296778)) (.spT (.lf 14897764 14897764) (.lf 16210703 16280963))) (.lf 21637173 21637173)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_181_p8 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27034656 27034656) (.lf 29635626 29808632)) (.spT (.lf 27023867 27023867) (.lf 29635626 29808632))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_181_p9 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228634025517751572870138429440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14885723 14885723) (.lf 16197396 16274355)) (.spT (.lf 14873738 14873738) (.lf 16181624 16258583))) (.lf 21620633 21620633)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_181_p10 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228634025517751572870138429440, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14861809 14861809) (.lf 16165853 16250705)) (.spT (.lf 14849935 14849935) (.lf 16157975 16234949))) (.lf 21604348 21604348)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_181_p11 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27013361 27013361) (.lf 29621176 29794119)) (.spT (.lf 27003134 27003134) (.lf 29621176 29794119))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_181 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15033977 15033977) (.lf 16336204 16411446)) (.spT (.lf 15021303 15021303) (.lf 16320266 16403477))) (.lf 21723771 21723771)) (.spT (.spC (.spT (.lf 15008689 15008689) (.lf 16304360 16388903)) (.spT (.lf 14996133 14996133) (.lf 16296399 16380942))) (.lf 21705924 21705924))) (.spC (.spT (.lf 27080682 27080682) (.lf 29675096 29845474)) (.spT (.lf 27068740 27068740) (.lf 29660599 29830977)))) (.spT (.spC (.spT (.spC (.spT (.lf 14983635 14983635) (.lf 16288445 16367881)) (.spT (.lf 14971196 14971196) (.lf 16272539 16351974))) (.lf 21688343 21688343)) (.spT (.spC (.spT (.lf 14958814 14958814) (.lf 16264608 16344065)) (.spT (.lf 14946490 14946490) (.lf 16248717 16328174))) (.lf 21671025 21671025))) (.spC (.spT (.lf 27057090 27057090) (.lf 29646131 29823102)) (.spT (.lf 27045730 27045730) (.lf 29646131 29823102))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14934223 14934223) (.lf 16242334 16319165)) (.spT (.lf 14922014 14922014) (.lf 16226488 16303318))) (.lf 21653970 21653970)) (.spT (.spC (.spT (.lf 14909860 14909860) (.lf 16218611 16296778)) (.spT (.lf 14897764 14897764) (.lf 16210703 16280963))) (.lf 21637173 21637173))) (.spC (.spT (.lf 27034656 27034656) (.lf 29635626 29808632)) (.spT (.lf 27023867 27023867) (.lf 29635626 29808632)))) (.spT (.spC (.spT (.spC (.spT (.lf 14885723 14885723) (.lf 16197396 16274355)) (.spT (.lf 14873738 14873738) (.lf 16181624 16258583))) (.lf 21620633 21620633)) (.spT (.spC (.spT (.lf 14861809 14861809) (.lf 16165853 16250705)) (.spT (.lf 14849935 14849935) (.lf 16157975 16234949))) (.lf 21604348 21604348))) (.spC (.spT (.lf 27013361 27013361) (.lf 29621176 29794119)) (.spT (.lf 27003134 27003134) (.lf 29621176 29794119)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228169798003019555267051257856, 0, true⟩) (by decide +kernel) c4_B0a_sub_181_p0 c4_B0a_sub_181_p1) c4_B0a_sub_181_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228324540507930227801413648384, 0, true⟩) (by decide +kernel) c4_B0a_sub_181_p3 c4_B0a_sub_181_p4) c4_B0a_sub_181_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228479283012840900335776038912, 0, true⟩) (by decide +kernel) c4_B0a_sub_181_p6 c4_B0a_sub_181_p7) c4_B0a_sub_181_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228634025517751572870138429440, 0, true⟩) (by decide +kernel) c4_B0a_sub_181_p9 c4_B0a_sub_181_p10) c4_B0a_sub_181_p11)))

private theorem c4_B0a_sub_182_p0 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228788768022662245404500819968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14838117 14838117) (.lf 16150180 16227206)) (.spT (.lf 14826353 14826353) (.lf 16142310 16219335))) (.lf 21588315 21588315)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_182_p1 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228788768022662245404500819968, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14814644 14814644) (.lf 16126561 16203602)) (.spT (.lf 14802988 14802988) (.lf 16118699 16195739))) (.lf 21572533 21572533)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_182_p2 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26993185 26993185) (.lf 29606916 29779817)) (.spT (.lf 26983512 26983512) (.lf 29606916 29779817))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_182_p3 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423228943510527572917938863210496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14791387 14791387) (.lf 16102965 16180057)) (.spT (.lf 14779840 14779840) (.lf 16095110 16172202))) (.lf 21556998 21556998)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_182_p4 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228943510527572917938863210496, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14768347 14768347) (.lf 16087240 16164347)) (.spT (.lf 14756906 14756906) (.lf 16071545 16148652))) (.lf 21541710 21541710)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_182_p5 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26974111 26974111) (.lf 29606902 29773162)) (.spT (.lf 26964982 26964982) (.lf 29592460 29758720))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_182_p6 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229098253032483590473225601024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14745519 14745519) (.lf 16063697 16138182)) (.spT (.lf 14734184 14734184) (.lf 16055858 16130343))) (.lf 21526665 21526665)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_182_p7 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229098253032483590473225601024, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14722902 14722902) (.lf 16040163 16114663)) (.spT (.lf 14711672 14711672) (.lf 16032331 16106831))) (.lf 21511862 21511862)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_182_p8 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26956121 26956121) (.lf 29592432 29758656)) (.spT (.lf 26947527 26947527) (.lf 29578003 29744228))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_182_p9 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229252995537394263007587991552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14700495 14700495) (.lf 16021985 16099397)) (.spT (.lf 14689369 14689369) (.lf 16014162 16083750))) (.lf 21497299 21497299)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_182_p10 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229252995537394263007587991552, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14678294 14678294) (.lf 16006384 16075995)) (.spT (.lf 14667271 14667271) (.lf 15990753 16068180))) (.lf 21482974 21482974)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_182_p11 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26939198 26939198) (.lf 29571238 29744150)) (.spT (.lf 26931131 26931131) (.lf 29571238 29729689))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_182 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14838117 14838117) (.lf 16150180 16227206)) (.spT (.lf 14826353 14826353) (.lf 16142310 16219335))) (.lf 21588315 21588315)) (.spT (.spC (.spT (.lf 14814644 14814644) (.lf 16126561 16203602)) (.spT (.lf 14802988 14802988) (.lf 16118699 16195739))) (.lf 21572533 21572533))) (.spC (.spT (.lf 26993185 26993185) (.lf 29606916 29779817)) (.spT (.lf 26983512 26983512) (.lf 29606916 29779817)))) (.spT (.spC (.spT (.spC (.spT (.lf 14791387 14791387) (.lf 16102965 16180057)) (.spT (.lf 14779840 14779840) (.lf 16095110 16172202))) (.lf 21556998 21556998)) (.spT (.spC (.spT (.lf 14768347 14768347) (.lf 16087240 16164347)) (.spT (.lf 14756906 14756906) (.lf 16071545 16148652))) (.lf 21541710 21541710))) (.spC (.spT (.lf 26974111 26974111) (.lf 29606902 29773162)) (.spT (.lf 26964982 26964982) (.lf 29592460 29758720))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14745519 14745519) (.lf 16063697 16138182)) (.spT (.lf 14734184 14734184) (.lf 16055858 16130343))) (.lf 21526665 21526665)) (.spT (.spC (.spT (.lf 14722902 14722902) (.lf 16040163 16114663)) (.spT (.lf 14711672 14711672) (.lf 16032331 16106831))) (.lf 21511862 21511862))) (.spC (.spT (.lf 26956121 26956121) (.lf 29592432 29758656)) (.spT (.lf 26947527 26947527) (.lf 29578003 29744228)))) (.spT (.spC (.spT (.spC (.spT (.lf 14700495 14700495) (.lf 16021985 16099397)) (.spT (.lf 14689369 14689369) (.lf 16014162 16083750))) (.lf 21497299 21497299)) (.spT (.spC (.spT (.lf 14678294 14678294) (.lf 16006384 16075995)) (.spT (.lf 14667271 14667271) (.lf 15990753 16068180))) (.lf 21482974 21482974))) (.spC (.spT (.lf 26939198 26939198) (.lf 29571238 29744150)) (.spT (.lf 26931131 26931131) (.lf 29571238 29729689)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228788768022662245404500819968, 0, true⟩) (by decide +kernel) c4_B0a_sub_182_p0 c4_B0a_sub_182_p1) c4_B0a_sub_182_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228943510527572917938863210496, 0, true⟩) (by decide +kernel) c4_B0a_sub_182_p3 c4_B0a_sub_182_p4) c4_B0a_sub_182_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229098253032483590473225601024, 0, true⟩) (by decide +kernel) c4_B0a_sub_182_p6 c4_B0a_sub_182_p7) c4_B0a_sub_182_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229252995537394263007587991552, 0, true⟩) (by decide +kernel) c4_B0a_sub_182_p9 c4_B0a_sub_182_p10) c4_B0a_sub_182_p11)))

private theorem c4_B0a_sub_183_p0 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229407738042304935541950382080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14656299 14656299) (.lf 15982968 16052632)) (.spT (.lf 14645378 14645378) (.lf 15975160 16052632))) (.lf 21468884 21468884)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_183_p1 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229407738042304935541950382080, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14634508 14634508) (.lf 15959589 16037077)) (.spT (.lf 14623688 14623688) (.lf 15943989 16021476))) (.lf 21455028 21455028)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_183_p2 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26923325 26923325) (.lf 29567475 29729689)) (.spT (.lf 26915778 26915778) (.lf 29567475 29729689))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_183_p3 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229562480547215608076312772608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14612918 14612918) (.lf 15941045 16015956)) (.spT (.lf 14602198 14602198) (.lf 15925523 16000434))) (.lf 21441404 21441404)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_183_p4 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229562480547215608076312772608, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14591527 14591527) (.lf 15925493 16000419)) (.spT (.lf 14580907 14580907) (.lf 15909986 15984912))) (.lf 21428011 21428011)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_183_p5 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26908487 26908487) (.lf 29556855 29717920)) (.spT (.lf 26901451 26901451) (.lf 29542416 29717920))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_183_p6 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229717223052126280610675163136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14570335 14570335) (.lf 15894457 15969436)) (.spT (.lf 14559813 14559813) (.lf 15894457 15969436))) (.lf 21414845 21414845)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_183_p7 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229717223052126280610675163136, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14549339 14549339) (.lf 15878935 15960310)) (.spT (.lf 14538914 14538914) (.lf 15871196 15944833))) (.lf 21401906 21401906)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_183_p8 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26894667 26894667) (.lf 29556855 29710998)) (.spT (.lf 26888135 26888135) (.lf 29556855 29710998))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_183_p9 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229871965557036953145037553664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14528537 14528537) (.lf 15863451 15933987)) (.spT (.lf 14518209 14518209) (.lf 15855716 15926252))) (.lf 21389192 21389192)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_183_p10 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229871965557036953145037553664, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14507928 14507928) (.lf 15840217 15918487)) (.spT (.lf 14497696 14497696) (.lf 15840217 15910760))) (.lf 21376700 21376700)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_183_p11 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26881851 26881851) (.lf 29556848 29710973)) (.spT (.lf 26875815 26875815) (.lf 29556848 29710973))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_183 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14656299 14656299) (.lf 15982968 16052632)) (.spT (.lf 14645378 14645378) (.lf 15975160 16052632))) (.lf 21468884 21468884)) (.spT (.spC (.spT (.lf 14634508 14634508) (.lf 15959589 16037077)) (.spT (.lf 14623688 14623688) (.lf 15943989 16021476))) (.lf 21455028 21455028))) (.spC (.spT (.lf 26923325 26923325) (.lf 29567475 29729689)) (.spT (.lf 26915778 26915778) (.lf 29567475 29729689)))) (.spT (.spC (.spT (.spC (.spT (.lf 14612918 14612918) (.lf 15941045 16015956)) (.spT (.lf 14602198 14602198) (.lf 15925523 16000434))) (.lf 21441404 21441404)) (.spT (.spC (.spT (.lf 14591527 14591527) (.lf 15925493 16000419)) (.spT (.lf 14580907 14580907) (.lf 15909986 15984912))) (.lf 21428011 21428011))) (.spC (.spT (.lf 26908487 26908487) (.lf 29556855 29717920)) (.spT (.lf 26901451 26901451) (.lf 29542416 29717920))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14570335 14570335) (.lf 15894457 15969436)) (.spT (.lf 14559813 14559813) (.lf 15894457 15969436))) (.lf 21414845 21414845)) (.spT (.spC (.spT (.lf 14549339 14549339) (.lf 15878935 15960310)) (.spT (.lf 14538914 14538914) (.lf 15871196 15944833))) (.lf 21401906 21401906))) (.spC (.spT (.lf 26894667 26894667) (.lf 29556855 29710998)) (.spT (.lf 26888135 26888135) (.lf 29556855 29710998)))) (.spT (.spC (.spT (.spC (.spT (.lf 14528537 14528537) (.lf 15863451 15933987)) (.spT (.lf 14518209 14518209) (.lf 15855716 15926252))) (.lf 21389192 21389192)) (.spT (.spC (.spT (.lf 14507928 14507928) (.lf 15840217 15918487)) (.spT (.lf 14497696 14497696) (.lf 15840217 15910760))) (.lf 21376700 21376700))) (.spC (.spT (.lf 26881851 26881851) (.lf 29556848 29710973)) (.spT (.lf 26875815 26875815) (.lf 29556848 29710973)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229407738042304935541950382080, 0, true⟩) (by decide +kernel) c4_B0a_sub_183_p0 c4_B0a_sub_183_p1) c4_B0a_sub_183_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229562480547215608076312772608, 0, true⟩) (by decide +kernel) c4_B0a_sub_183_p3 c4_B0a_sub_183_p4) c4_B0a_sub_183_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229717223052126280610675163136, 0, true⟩) (by decide +kernel) c4_B0a_sub_183_p6 c4_B0a_sub_183_p7) c4_B0a_sub_183_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229871965557036953145037553664, 0, true⟩) (by decide +kernel) c4_B0a_sub_183_p9 c4_B0a_sub_183_p10) c4_B0a_sub_183_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15245021 15245021) (.lf 16533089 16613526)) (.spT (.lf 15231362 15231362) (.lf 16516928 16605445))) (.lf 21876438 21876438)) (.spT (.spC (.spT (.lf 15217768 15217768) (.lf 16500826 16590633)) (.spT (.lf 15204237 15204237) (.lf 16492757 16574495))) (.lf 21856369 21856369))) (.spC (.spT (.lf 27187042 27187042) (.lf 32497646 32497646)) (.spT (.lf 27172670 27172670) (.lf 29739502 29928656)))) (.spT (.spC (.spT (.spC (.spT (.lf 15190769 15190769) (.lf 16479603 16566561)) (.spT (.lf 15177364 15177364) (.lf 16471560 16550475))) (.lf 21836587 21836587)) (.spT (.spC (.spT (.lf 15164022 15164022) (.lf 16455474 16537274)) (.spT (.lf 15150742 15150742) (.lf 16439405 16521204))) (.lf 21817090 21817090))) (.spC (.spT (.lf 27158611 27158611) (.lf 29724994 29914079)) (.spT (.lf 27144862 27144862) (.lf 29710487 29899572))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15137524 15137524) (.lf 16431397 16513272)) (.spT (.lf 15124368 15124368) (.lf 16415351 16497226))) (.lf 21797873 21797873)) (.spT (.spC (.spT (.lf 15111273 15111273) (.lf 16404730 16489207)) (.spT (.lf 15098240 15098240) (.lf 16388717 16473194))) (.lf 21778936 21778936))) (.spC (.spT (.lf 27131421 27131421) (.lf 29700126 29889130)) (.spT (.lf 27118286 27118286) (.lf 29700126 29874621)))) (.spT (.spC (.spT (.spC (.spT (.lf 15085267 15085267) (.lf 16379840 16464350)) (.spT (.lf 15072354 15072354) (.lf 16363844 16448354))) (.lf 21760275 21760275)) (.spT (.spC (.spT (.lf 15059502 15059502) (.lf 16355858 16440395)) (.spT (.lf 15046710 15046710) (.lf 16339885 16424422))) (.lf 21741888 21741888))) (.spC (.spT (.lf 27105452 27105452) (.lf 29685631 29860093)) (.spT (.lf 27092919 27092919) (.lf 29685631 29860093)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15033977 15033977) (.lf 16336204 16411446)) (.spT (.lf 15021303 15021303) (.lf 16320266 16403477))) (.lf 21723771 21723771)) (.spT (.spC (.spT (.lf 15008689 15008689) (.lf 16304360 16388903)) (.spT (.lf 14996133 14996133) (.lf 16296399 16380942))) (.lf 21705924 21705924))) (.spC (.spT (.lf 27080682 27080682) (.lf 29675096 29845474)) (.spT (.lf 27068740 27068740) (.lf 29660599 29830977)))) (.spT (.spC (.spT (.spC (.spT (.lf 14983635 14983635) (.lf 16288445 16367881)) (.spT (.lf 14971196 14971196) (.lf 16272539 16351974))) (.lf 21688343 21688343)) (.spT (.spC (.spT (.lf 14958814 14958814) (.lf 16264608 16344065)) (.spT (.lf 14946490 14946490) (.lf 16248717 16328174))) (.lf 21671025 21671025))) (.spC (.spT (.lf 27057090 27057090) (.lf 29646131 29823102)) (.spT (.lf 27045730 27045730) (.lf 29646131 29823102))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14934223 14934223) (.lf 16242334 16319165)) (.spT (.lf 14922014 14922014) (.lf 16226488 16303318))) (.lf 21653970 21653970)) (.spT (.spC (.spT (.lf 14909860 14909860) (.lf 16218611 16296778)) (.spT (.lf 14897764 14897764) (.lf 16210703 16280963))) (.lf 21637173 21637173))) (.spC (.spT (.lf 27034656 27034656) (.lf 29635626 29808632)) (.spT (.lf 27023867 27023867) (.lf 29635626 29808632)))) (.spT (.spC (.spT (.spC (.spT (.lf 14885723 14885723) (.lf 16197396 16274355)) (.spT (.lf 14873738 14873738) (.lf 16181624 16258583))) (.lf 21620633 21620633)) (.spT (.spC (.spT (.lf 14861809 14861809) (.lf 16165853 16250705)) (.spT (.lf 14849935 14849935) (.lf 16157975 16234949))) (.lf 21604348 21604348))) (.spC (.spT (.lf 27013361 27013361) (.lf 29621176 29794119)) (.spT (.lf 27003134 27003134) (.lf 29621176 29794119)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14838117 14838117) (.lf 16150180 16227206)) (.spT (.lf 14826353 14826353) (.lf 16142310 16219335))) (.lf 21588315 21588315)) (.spT (.spC (.spT (.lf 14814644 14814644) (.lf 16126561 16203602)) (.spT (.lf 14802988 14802988) (.lf 16118699 16195739))) (.lf 21572533 21572533))) (.spC (.spT (.lf 26993185 26993185) (.lf 29606916 29779817)) (.spT (.lf 26983512 26983512) (.lf 29606916 29779817)))) (.spT (.spC (.spT (.spC (.spT (.lf 14791387 14791387) (.lf 16102965 16180057)) (.spT (.lf 14779840 14779840) (.lf 16095110 16172202))) (.lf 21556998 21556998)) (.spT (.spC (.spT (.lf 14768347 14768347) (.lf 16087240 16164347)) (.spT (.lf 14756906 14756906) (.lf 16071545 16148652))) (.lf 21541710 21541710))) (.spC (.spT (.lf 26974111 26974111) (.lf 29606902 29773162)) (.spT (.lf 26964982 26964982) (.lf 29592460 29758720))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14745519 14745519) (.lf 16063697 16138182)) (.spT (.lf 14734184 14734184) (.lf 16055858 16130343))) (.lf 21526665 21526665)) (.spT (.spC (.spT (.lf 14722902 14722902) (.lf 16040163 16114663)) (.spT (.lf 14711672 14711672) (.lf 16032331 16106831))) (.lf 21511862 21511862))) (.spC (.spT (.lf 26956121 26956121) (.lf 29592432 29758656)) (.spT (.lf 26947527 26947527) (.lf 29578003 29744228)))) (.spT (.spC (.spT (.spC (.spT (.lf 14700495 14700495) (.lf 16021985 16099397)) (.spT (.lf 14689369 14689369) (.lf 16014162 16083750))) (.lf 21497299 21497299)) (.spT (.spC (.spT (.lf 14678294 14678294) (.lf 16006384 16075995)) (.spT (.lf 14667271 14667271) (.lf 15990753 16068180))) (.lf 21482974 21482974))) (.spC (.spT (.lf 26939198 26939198) (.lf 29571238 29744150)) (.spT (.lf 26931131 26931131) (.lf 29571238 29729689)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14656299 14656299) (.lf 15982968 16052632)) (.spT (.lf 14645378 14645378) (.lf 15975160 16052632))) (.lf 21468884 21468884)) (.spT (.spC (.spT (.lf 14634508 14634508) (.lf 15959589 16037077)) (.spT (.lf 14623688 14623688) (.lf 15943989 16021476))) (.lf 21455028 21455028))) (.spC (.spT (.lf 26923325 26923325) (.lf 29567475 29729689)) (.spT (.lf 26915778 26915778) (.lf 29567475 29729689)))) (.spT (.spC (.spT (.spC (.spT (.lf 14612918 14612918) (.lf 15941045 16015956)) (.spT (.lf 14602198 14602198) (.lf 15925523 16000434))) (.lf 21441404 21441404)) (.spT (.spC (.spT (.lf 14591527 14591527) (.lf 15925493 16000419)) (.spT (.lf 14580907 14580907) (.lf 15909986 15984912))) (.lf 21428011 21428011))) (.spC (.spT (.lf 26908487 26908487) (.lf 29556855 29717920)) (.spT (.lf 26901451 26901451) (.lf 29542416 29717920))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14570335 14570335) (.lf 15894457 15969436)) (.spT (.lf 14559813 14559813) (.lf 15894457 15969436))) (.lf 21414845 21414845)) (.spT (.spC (.spT (.lf 14549339 14549339) (.lf 15878935 15960310)) (.spT (.lf 14538914 14538914) (.lf 15871196 15944833))) (.lf 21401906 21401906))) (.spC (.spT (.lf 26894667 26894667) (.lf 29556855 29710998)) (.spT (.lf 26888135 26888135) (.lf 29556855 29710998)))) (.spT (.spC (.spT (.spC (.spT (.lf 14528537 14528537) (.lf 15863451 15933987)) (.spT (.lf 14518209 14518209) (.lf 15855716 15926252))) (.lf 21389192 21389192)) (.spT (.spC (.spT (.lf 14507928 14507928) (.lf 15840217 15918487)) (.spT (.lf 14497696 14497696) (.lf 15840217 15910760))) (.lf 21376700 21376700))) (.spC (.spT (.lf 26881851 26881851) (.lf 29556848 29710973)) (.spT (.lf 26875815 26875815) (.lf 29556848 29710973)))))) = true) :=
  ⟨c4_B0a_sub_180, c4_B0a_sub_181, c4_B0a_sub_182, c4_B0a_sub_183⟩
