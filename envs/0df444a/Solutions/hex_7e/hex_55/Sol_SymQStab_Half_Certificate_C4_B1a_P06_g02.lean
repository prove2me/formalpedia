-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P06_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:28:38.811554+00:00
-- url     : https://prove2.me/submissions/7bbabcff-a783-42d0-a30c-be28cbf28f8d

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

private theorem c4_B1a_sub_111_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220703472141079605484065914880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13081011 13081011) (.lf 13991187 14643729)) (.spT (.lf 13069743 13069743) (.lf 13977537 14630079))) (.lf 19391404 19391404)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_111_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220703472141079605484065914880, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13058509 13058509) (.lf 13970565 14623336)) (.spT (.lf 13047310 13047310) (.lf 13963753 14609713))) (.lf 19370400 19370400)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_111_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24444229 24444229) (.lf 26288664 27548509)) (.spT (.lf 24424396 24424396) (.lf 26263004 27522849))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_111_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13036145 13036145) (.lf 13947850 14603471)) (.spT (.lf 13025014 13025014) (.lf 13934242 14583059))) (.lf 19349552 19349552)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_111_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13013917 13013917) (.lf 13927435 14575100)) (.spT (.lf 13002854 13002854) (.lf 13913834 14561499))) (.lf 19328859 19328859)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_111_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24404734 24404734) (.lf 26250193 27512085)) (.spT (.lf 24385242 24385242) (.lf 26224570 27486462))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_111_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12991824 12991824) (.lf 13907030 14554211)) (.spT (.lf 12980828 12980828) (.lf 13893455 14540636))) (.lf 19308320 19308320)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_111_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12969865 12969865) (.lf 13881792 14527844)) (.spT (.lf 12958936 12958936) (.lf 13868262 14514314))) (.lf 19287933 19287933)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_111_p8 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24365918 24365918) (.lf 26211728 27462730)) (.spT (.lf 24346762 24346762) (.lf 26198941 27449944))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_111_p9 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12948040 12948040) (.lf 13868262 14506915)) (.spT (.lf 12937176 12937176) (.lf 13854745 14493398))) (.lf 19267698 19267698)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_111_p10 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12926346 12926346) (.lf 13841202 14479966)) (.spT (.lf 12915548 12915548) (.lf 13834450 14473215))) (.lf 19247612 19247612)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_111_p11 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24327772 24327772) (.lf 26173344 27423860)) (.spT (.lf 24308947 24308947) (.lf 26160583 27411099))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_111 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13081011 13081011) (.lf 13991187 14643729)) (.spT (.lf 13069743 13069743) (.lf 13977537 14630079))) (.lf 19391404 19391404)) (.spT (.spC (.spT (.lf 13058509 13058509) (.lf 13970565 14623336)) (.spT (.lf 13047310 13047310) (.lf 13963753 14609713))) (.lf 19370400 19370400))) (.spC (.spT (.lf 24444229 24444229) (.lf 26288664 27548509)) (.spT (.lf 24424396 24424396) (.lf 26263004 27522849)))) (.spT (.spC (.spT (.spC (.spT (.lf 13036145 13036145) (.lf 13947850 14603471)) (.spT (.lf 13025014 13025014) (.lf 13934242 14583059))) (.lf 19349552 19349552)) (.spT (.spC (.spT (.lf 13013917 13013917) (.lf 13927435 14575100)) (.spT (.lf 13002854 13002854) (.lf 13913834 14561499))) (.lf 19328859 19328859))) (.spC (.spT (.lf 24404734 24404734) (.lf 26250193 27512085)) (.spT (.lf 24385242 24385242) (.lf 26224570 27486462))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12991824 12991824) (.lf 13907030 14554211)) (.spT (.lf 12980828 12980828) (.lf 13893455 14540636))) (.lf 19308320 19308320)) (.spT (.spC (.spT (.lf 12969865 12969865) (.lf 13881792 14527844)) (.spT (.lf 12958936 12958936) (.lf 13868262 14514314))) (.lf 19287933 19287933))) (.spC (.spT (.lf 24365918 24365918) (.lf 26211728 27462730)) (.spT (.lf 24346762 24346762) (.lf 26198941 27449944)))) (.spT (.spC (.spT (.spC (.spT (.lf 12948040 12948040) (.lf 13868262 14506915)) (.spT (.lf 12937176 12937176) (.lf 13854745 14493398))) (.lf 19267698 19267698)) (.spT (.spC (.spT (.lf 12926346 12926346) (.lf 13841202 14479966)) (.spT (.lf 12915548 12915548) (.lf 13834450 14473215))) (.lf 19247612 19247612))) (.spC (.spT (.lf 24327772 24327772) (.lf 26173344 27423860)) (.spT (.lf 24308947 24308947) (.lf 26160583 27411099)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220703472141079605484065914880, 0, true⟩) (by decide +kernel) c4_B1a_sub_111_p0 c4_B1a_sub_111_p1) c4_B1a_sub_111_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩) (by decide +kernel) c4_B1a_sub_111_p3 c4_B1a_sub_111_p4) c4_B1a_sub_111_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩) (by decide +kernel) c4_B1a_sub_111_p6 c4_B1a_sub_111_p7) c4_B1a_sub_111_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩) (by decide +kernel) c4_B1a_sub_111_p9 c4_B1a_sub_111_p10) c4_B1a_sub_111_p11)))

private theorem c4_B1a_sub_112_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12904783 12904783) (.lf 13820952 14457816)) (.spT (.lf 12894050 12894050) (.lf 13814211 14451074))) (.lf 19227675 19227675)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_112_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12883350 12883350) (.lf 13807429 14441276)) (.spT (.lf 12872682 12872682) (.lf 13793958 14427806))) (.lf 19207886 19207886)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_112_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24290285 24290285) (.lf 26154107 27393857)) (.spT (.lf 24271785 24271785) (.lf 26128541 27368291))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_112_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12862045 12862045) (.lf 13784413 14419460)) (.spT (.lf 12851441 12851441) (.lf 13777689 14406012))) (.lf 19188243 19188243)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_112_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12840869 12840869) (.lf 13764260 14392700)) (.spT (.lf 12830328 12830328) (.lf 13757542 14385983))) (.lf 19168746 19168746)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_112_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24253446 24253446) (.lf 26115832 27344873)) (.spT (.lf 24235267 24235267) (.lf 26103068 27332109))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_112_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12819818 12819818) (.lf 13744094 14373120)) (.spT (.lf 12809341 12809341) (.lf 13737383 14359698))) (.lf 19149392 19149392)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_112_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12798894 12798894) (.lf 13724001 14352001)) (.spT (.lf 12788478 12788478) (.lf 13717299 14338599))) (.lf 19130181 19130181)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_112_p8 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24217245 24217245) (.lf 26077614 27306186)) (.spT (.lf 24199381 24199381) (.lf 26064875 27293446))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_112_p9 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12778094 12778094) (.lf 13710595 14332363)) (.spT (.lf 12767740 12767740) (.lf 13697206 14318974))) (.lf 19111113 19111113)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_112_p10 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12757417 12757417) (.lf 13690531 14311213)) (.spT (.lf 12747125 12747125) (.lf 13677154 14297837))) (.lf 19092184 19092184)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_112_p11 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24181672 24181672) (.lf 26052154 27267642)) (.spT (.lf 24164118 24164118) (.lf 26039433 27254921))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_112 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12904783 12904783) (.lf 13820952 14457816)) (.spT (.lf 12894050 12894050) (.lf 13814211 14451074))) (.lf 19227675 19227675)) (.spT (.spC (.spT (.lf 12883350 12883350) (.lf 13807429 14441276)) (.spT (.lf 12872682 12872682) (.lf 13793958 14427806))) (.lf 19207886 19207886))) (.spC (.spT (.lf 24290285 24290285) (.lf 26154107 27393857)) (.spT (.lf 24271785 24271785) (.lf 26128541 27368291)))) (.spT (.spC (.spT (.spC (.spT (.lf 12862045 12862045) (.lf 13784413 14419460)) (.spT (.lf 12851441 12851441) (.lf 13777689 14406012))) (.lf 19188243 19188243)) (.spT (.spC (.spT (.lf 12840869 12840869) (.lf 13764260 14392700)) (.spT (.lf 12830328 12830328) (.lf 13757542 14385983))) (.lf 19168746 19168746))) (.spC (.spT (.lf 24253446 24253446) (.lf 26115832 27344873)) (.spT (.lf 24235267 24235267) (.lf 26103068 27332109))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12819818 12819818) (.lf 13744094 14373120)) (.spT (.lf 12809341 12809341) (.lf 13737383 14359698))) (.lf 19149392 19149392)) (.spT (.spC (.spT (.lf 12798894 12798894) (.lf 13724001 14352001)) (.spT (.lf 12788478 12788478) (.lf 13717299 14338599))) (.lf 19130181 19130181))) (.spC (.spT (.lf 24217245 24217245) (.lf 26077614 27306186)) (.spT (.lf 24199381 24199381) (.lf 26064875 27293446)))) (.spT (.spC (.spT (.spC (.spT (.lf 12778094 12778094) (.lf 13710595 14332363)) (.spT (.lf 12767740 12767740) (.lf 13697206 14318974))) (.lf 19111113 19111113)) (.spT (.spC (.spT (.lf 12757417 12757417) (.lf 13690531 14311213)) (.spT (.lf 12747125 12747125) (.lf 13677154 14297837))) (.lf 19092184 19092184))) (.spC (.spT (.lf 24181672 24181672) (.lf 26052154 27267642)) (.spT (.lf 24164118 24164118) (.lf 26039433 27254921)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩) (by decide +kernel) c4_B1a_sub_112_p0 c4_B1a_sub_112_p1) c4_B1a_sub_112_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩) (by decide +kernel) c4_B1a_sub_112_p3 c4_B1a_sub_112_p4) c4_B1a_sub_112_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩) (by decide +kernel) c4_B1a_sub_112_p6 c4_B1a_sub_112_p7) c4_B1a_sub_112_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩) (by decide +kernel) c4_B1a_sub_112_p9 c4_B1a_sub_112_p10) c4_B1a_sub_112_p11)))

private theorem c4_B1a_sub_113_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12736864 12736864) (.lf 13671428 14290162)) (.spT (.lf 12726632 12726632) (.lf 13658071 14276804))) (.lf 19073396 19073396)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_113_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12716431 12716431) (.lf 13651405 14263576)) (.spT (.lf 12706260 12706260) (.lf 13638061 14256904))) (.lf 19054746 19054746)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_113_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24146717 24146717) (.lf 26015804 27233337)) (.spT (.lf 24129468 24129468) (.lf 26003101 27220634))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_113_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12696120 12696120) (.lf 13624758 14241648)) (.spT (.lf 12686009 12686009) (.lf 13624758 14234983))) (.lf 19036233 19036233)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_113_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12675928 12675928) (.lf 13611447 14221845)) (.spT (.lf 12665876 12665876) (.lf 13604791 14215189))) (.lf 19017856 19017856)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_113_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24112371 24112371) (.lf 25990416 27197307)) (.spT (.lf 24095423 24095423) (.lf 25977732 27184622))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_113_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12655854 12655854) (.lf 13591531 14201293)) (.spT (.lf 12645862 12645862) (.lf 13578232 14187994))) (.lf 18999615 18999615)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_113_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12635899 12635899) (.lf 13578245 14181474)) (.spT (.lf 12625965 12625965) (.lf 13564959 14174831))) (.lf 18981508 18981508)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_113_p8 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24078624 24078624) (.lf 25952363 27158772)) (.spT (.lf 24061972 24061972) (.lf 25952363 27146113))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_113_p9 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12616060 12616060) (.lf 13553812 14162361)) (.spT (.lf 12606184 12606184) (.lf 13547206 14149151))) (.lf 18963534 18963534)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_113_p10 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12596337 12596337) (.lf 13533977 14142692)) (.spT (.lf 12586519 12586519) (.lf 13527381 14129501))) (.lf 18945692 18945692)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_113_p11 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24045467 24045467) (.lf 25939647 27133055)) (.spT (.lf 24029107 24029107) (.lf 25914365 27107773))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_113 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12736864 12736864) (.lf 13671428 14290162)) (.spT (.lf 12726632 12726632) (.lf 13658071 14276804))) (.lf 19073396 19073396)) (.spT (.spC (.spT (.lf 12716431 12716431) (.lf 13651405 14263576)) (.spT (.lf 12706260 12706260) (.lf 13638061 14256904))) (.lf 19054746 19054746))) (.spC (.spT (.lf 24146717 24146717) (.lf 26015804 27233337)) (.spT (.lf 24129468 24129468) (.lf 26003101 27220634)))) (.spT (.spC (.spT (.spC (.spT (.lf 12696120 12696120) (.lf 13624758 14241648)) (.spT (.lf 12686009 12686009) (.lf 13624758 14234983))) (.lf 19036233 19036233)) (.spT (.spC (.spT (.lf 12675928 12675928) (.lf 13611447 14221845)) (.spT (.lf 12665876 12665876) (.lf 13604791 14215189))) (.lf 19017856 19017856))) (.spC (.spT (.lf 24112371 24112371) (.lf 25990416 27197307)) (.spT (.lf 24095423 24095423) (.lf 25977732 27184622))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12655854 12655854) (.lf 13591531 14201293)) (.spT (.lf 12645862 12645862) (.lf 13578232 14187994))) (.lf 18999615 18999615)) (.spT (.spC (.spT (.lf 12635899 12635899) (.lf 13578245 14181474)) (.spT (.lf 12625965 12625965) (.lf 13564959 14174831))) (.lf 18981508 18981508))) (.spC (.spT (.lf 24078624 24078624) (.lf 25952363 27158772)) (.spT (.lf 24061972 24061972) (.lf 25952363 27146113)))) (.spT (.spC (.spT (.spC (.spT (.lf 12616060 12616060) (.lf 13553812 14162361)) (.spT (.lf 12606184 12606184) (.lf 13547206 14149151))) (.lf 18963534 18963534)) (.spT (.spC (.spT (.lf 12596337 12596337) (.lf 13533977 14142692)) (.spT (.lf 12586519 12586519) (.lf 13527381 14129501))) (.lf 18945692 18945692))) (.spC (.spT (.lf 24045467 24045467) (.lf 25939647 27133055)) (.spT (.lf 24029107 24029107) (.lf 25914365 27107773)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩) (by decide +kernel) c4_B1a_sub_113_p0 c4_B1a_sub_113_p1) c4_B1a_sub_113_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩) (by decide +kernel) c4_B1a_sub_113_p3 c4_B1a_sub_113_p4) c4_B1a_sub_113_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩) (by decide +kernel) c4_B1a_sub_113_p6 c4_B1a_sub_113_p7) c4_B1a_sub_113_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩) (by decide +kernel) c4_B1a_sub_113_p9 c4_B1a_sub_113_p10) c4_B1a_sub_113_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13081011 13081011) (.lf 13991187 14643729)) (.spT (.lf 13069743 13069743) (.lf 13977537 14630079))) (.lf 19391404 19391404)) (.spT (.spC (.spT (.lf 13058509 13058509) (.lf 13970565 14623336)) (.spT (.lf 13047310 13047310) (.lf 13963753 14609713))) (.lf 19370400 19370400))) (.spC (.spT (.lf 24444229 24444229) (.lf 26288664 27548509)) (.spT (.lf 24424396 24424396) (.lf 26263004 27522849)))) (.spT (.spC (.spT (.spC (.spT (.lf 13036145 13036145) (.lf 13947850 14603471)) (.spT (.lf 13025014 13025014) (.lf 13934242 14583059))) (.lf 19349552 19349552)) (.spT (.spC (.spT (.lf 13013917 13013917) (.lf 13927435 14575100)) (.spT (.lf 13002854 13002854) (.lf 13913834 14561499))) (.lf 19328859 19328859))) (.spC (.spT (.lf 24404734 24404734) (.lf 26250193 27512085)) (.spT (.lf 24385242 24385242) (.lf 26224570 27486462))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12991824 12991824) (.lf 13907030 14554211)) (.spT (.lf 12980828 12980828) (.lf 13893455 14540636))) (.lf 19308320 19308320)) (.spT (.spC (.spT (.lf 12969865 12969865) (.lf 13881792 14527844)) (.spT (.lf 12958936 12958936) (.lf 13868262 14514314))) (.lf 19287933 19287933))) (.spC (.spT (.lf 24365918 24365918) (.lf 26211728 27462730)) (.spT (.lf 24346762 24346762) (.lf 26198941 27449944)))) (.spT (.spC (.spT (.spC (.spT (.lf 12948040 12948040) (.lf 13868262 14506915)) (.spT (.lf 12937176 12937176) (.lf 13854745 14493398))) (.lf 19267698 19267698)) (.spT (.spC (.spT (.lf 12926346 12926346) (.lf 13841202 14479966)) (.spT (.lf 12915548 12915548) (.lf 13834450 14473215))) (.lf 19247612 19247612))) (.spC (.spT (.lf 24327772 24327772) (.lf 26173344 27423860)) (.spT (.lf 24308947 24308947) (.lf 26160583 27411099)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12904783 12904783) (.lf 13820952 14457816)) (.spT (.lf 12894050 12894050) (.lf 13814211 14451074))) (.lf 19227675 19227675)) (.spT (.spC (.spT (.lf 12883350 12883350) (.lf 13807429 14441276)) (.spT (.lf 12872682 12872682) (.lf 13793958 14427806))) (.lf 19207886 19207886))) (.spC (.spT (.lf 24290285 24290285) (.lf 26154107 27393857)) (.spT (.lf 24271785 24271785) (.lf 26128541 27368291)))) (.spT (.spC (.spT (.spC (.spT (.lf 12862045 12862045) (.lf 13784413 14419460)) (.spT (.lf 12851441 12851441) (.lf 13777689 14406012))) (.lf 19188243 19188243)) (.spT (.spC (.spT (.lf 12840869 12840869) (.lf 13764260 14392700)) (.spT (.lf 12830328 12830328) (.lf 13757542 14385983))) (.lf 19168746 19168746))) (.spC (.spT (.lf 24253446 24253446) (.lf 26115832 27344873)) (.spT (.lf 24235267 24235267) (.lf 26103068 27332109))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12819818 12819818) (.lf 13744094 14373120)) (.spT (.lf 12809341 12809341) (.lf 13737383 14359698))) (.lf 19149392 19149392)) (.spT (.spC (.spT (.lf 12798894 12798894) (.lf 13724001 14352001)) (.spT (.lf 12788478 12788478) (.lf 13717299 14338599))) (.lf 19130181 19130181))) (.spC (.spT (.lf 24217245 24217245) (.lf 26077614 27306186)) (.spT (.lf 24199381 24199381) (.lf 26064875 27293446)))) (.spT (.spC (.spT (.spC (.spT (.lf 12778094 12778094) (.lf 13710595 14332363)) (.spT (.lf 12767740 12767740) (.lf 13697206 14318974))) (.lf 19111113 19111113)) (.spT (.spC (.spT (.lf 12757417 12757417) (.lf 13690531 14311213)) (.spT (.lf 12747125 12747125) (.lf 13677154 14297837))) (.lf 19092184 19092184))) (.spC (.spT (.lf 24181672 24181672) (.lf 26052154 27267642)) (.spT (.lf 24164118 24164118) (.lf 26039433 27254921)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12736864 12736864) (.lf 13671428 14290162)) (.spT (.lf 12726632 12726632) (.lf 13658071 14276804))) (.lf 19073396 19073396)) (.spT (.spC (.spT (.lf 12716431 12716431) (.lf 13651405 14263576)) (.spT (.lf 12706260 12706260) (.lf 13638061 14256904))) (.lf 19054746 19054746))) (.spC (.spT (.lf 24146717 24146717) (.lf 26015804 27233337)) (.spT (.lf 24129468 24129468) (.lf 26003101 27220634)))) (.spT (.spC (.spT (.spC (.spT (.lf 12696120 12696120) (.lf 13624758 14241648)) (.spT (.lf 12686009 12686009) (.lf 13624758 14234983))) (.lf 19036233 19036233)) (.spT (.spC (.spT (.lf 12675928 12675928) (.lf 13611447 14221845)) (.spT (.lf 12665876 12665876) (.lf 13604791 14215189))) (.lf 19017856 19017856))) (.spC (.spT (.lf 24112371 24112371) (.lf 25990416 27197307)) (.spT (.lf 24095423 24095423) (.lf 25977732 27184622))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12655854 12655854) (.lf 13591531 14201293)) (.spT (.lf 12645862 12645862) (.lf 13578232 14187994))) (.lf 18999615 18999615)) (.spT (.spC (.spT (.lf 12635899 12635899) (.lf 13578245 14181474)) (.spT (.lf 12625965 12625965) (.lf 13564959 14174831))) (.lf 18981508 18981508))) (.spC (.spT (.lf 24078624 24078624) (.lf 25952363 27158772)) (.spT (.lf 24061972 24061972) (.lf 25952363 27146113)))) (.spT (.spC (.spT (.spC (.spT (.lf 12616060 12616060) (.lf 13553812 14162361)) (.spT (.lf 12606184 12606184) (.lf 13547206 14149151))) (.lf 18963534 18963534)) (.spT (.spC (.spT (.lf 12596337 12596337) (.lf 13533977 14142692)) (.spT (.lf 12586519 12586519) (.lf 13527381 14129501))) (.lf 18945692 18945692))) (.spC (.spT (.lf 24045467 24045467) (.lf 25939647 27133055)) (.spT (.lf 24029107 24029107) (.lf 25914365 27107773)))))) = true) :=
  ⟨c4_B1a_sub_111, c4_B1a_sub_112, c4_B1a_sub_113⟩
