-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P10_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:18:14.41683+00:00
-- url     : https://prove2.me/submissions/743fda90-bd07-4edb-ab46-fd336ed42e4b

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

private theorem c4_B0c_sub_161_p0 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230026708061947625679399944192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14627564 14627564) (.lf 15892078 16127599)) (.spT (.lf 14617328 14617328) (.lf 15884325 16112095))) (.lf 21570963 21570963)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_161_p1 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230026708061947625679399944192, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14607140 14607140) (.lf 15876528 16104345)) (.spT (.lf 14596999 14596999) (.lf 15868783 16088856))) (.lf 21558795 21558795)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_161_p2 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27129781 27129781) (.lf 29653617 30112095)) (.spT (.lf 27124181 27124181) (.lf 29653617 30112095))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_161_p3 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230181450566858298213762334720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14586905 14586905) (.lf 15861076 16084869)) (.spT (.lf 14576858 14576858) (.lf 15845579 16069373))) (.lf 21546847 21546847)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_161_p4 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230181450566858298213762334720, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14566858 14566858) (.lf 15837770 16061645)) (.spT (.lf 14556905 14556905) (.lf 15830037 16053912))) (.lf 21535117 21535117)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_161_p5 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27118824 27118824) (.lf 29668061 30114702)) (.spT (.lf 27113711 27113711) (.lf 29668061 30114702))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_161_p6 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230336193071768970748124725248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14546997 14546997) (.lf 15822315 16046260)) (.spT (.lf 14537136 14537136) (.lf 15814586 16038531))) (.lf 21523604 21523604)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_161_p7 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230336193071768970748124725248, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14527321 14527321) (.lf 15809161 16020271)) (.spT (.lf 14517552 14517552) (.lf 15793737 16012559))) (.lf 21512305 21512305)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_161_p8 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27108838 27108838) (.lf 29653589 30100191)) (.spT (.lf 27104205 27104205) (.lf 29653589 30100191))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_161_p9 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230490935576679643282487115776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14507829 14507829) (.lf 15786025 16004970)) (.spT (.lf 14498150 14498150) (.lf 15778321 15997266))) (.lf 21501220 21501220)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_161_p10 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230490935576679643282487115776, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14488517 14488517) (.lf 15770549 15989521)) (.spT (.lf 14478929 14478929) (.lf 15762852 15981825))) (.lf 21490346 21490346)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_161_p11 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27099809 27099809) (.lf 29661058 30100021)) (.spT (.lf 27095649 27095649) (.lf 29661058 30100021))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_161 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14627564 14627564) (.lf 15892078 16127599)) (.spT (.lf 14617328 14617328) (.lf 15884325 16112095))) (.lf 21570963 21570963)) (.spT (.spC (.spT (.lf 14607140 14607140) (.lf 15876528 16104345)) (.spT (.lf 14596999 14596999) (.lf 15868783 16088856))) (.lf 21558795 21558795))) (.spC (.spT (.lf 27129781 27129781) (.lf 29653617 30112095)) (.spT (.lf 27124181 27124181) (.lf 29653617 30112095)))) (.spT (.spC (.spT (.spC (.spT (.lf 14586905 14586905) (.lf 15861076 16084869)) (.spT (.lf 14576858 14576858) (.lf 15845579 16069373))) (.lf 21546847 21546847)) (.spT (.spC (.spT (.lf 14566858 14566858) (.lf 15837770 16061645)) (.spT (.lf 14556905 14556905) (.lf 15830037 16053912))) (.lf 21535117 21535117))) (.spC (.spT (.lf 27118824 27118824) (.lf 29668061 30114702)) (.spT (.lf 27113711 27113711) (.lf 29668061 30114702))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14546997 14546997) (.lf 15822315 16046260)) (.spT (.lf 14537136 14537136) (.lf 15814586 16038531))) (.lf 21523604 21523604)) (.spT (.spC (.spT (.lf 14527321 14527321) (.lf 15809161 16020271)) (.spT (.lf 14517552 14517552) (.lf 15793737 16012559))) (.lf 21512305 21512305))) (.spC (.spT (.lf 27108838 27108838) (.lf 29653589 30100191)) (.spT (.lf 27104205 27104205) (.lf 29653589 30100191)))) (.spT (.spC (.spT (.spC (.spT (.lf 14507829 14507829) (.lf 15786025 16004970)) (.spT (.lf 14498150 14498150) (.lf 15778321 15997266))) (.lf 21501220 21501220)) (.spT (.spC (.spT (.lf 14488517 14488517) (.lf 15770549 15989521)) (.spT (.lf 14478929 14478929) (.lf 15762852 15981825))) (.lf 21490346 21490346))) (.spC (.spT (.lf 27099809 27099809) (.lf 29661058 30100021)) (.spT (.lf 27095649 27095649) (.lf 29661058 30100021)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230026708061947625679399944192, 0, true⟩) (by decide +kernel) c4_B0c_sub_161_p0 c4_B0c_sub_161_p1) c4_B0c_sub_161_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230181450566858298213762334720, 0, true⟩) (by decide +kernel) c4_B0c_sub_161_p3 c4_B0c_sub_161_p4) c4_B0c_sub_161_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230336193071768970748124725248, 0, true⟩) (by decide +kernel) c4_B0c_sub_161_p6 c4_B0c_sub_161_p7) c4_B0c_sub_161_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230490935576679643282487115776, 0, true⟩) (by decide +kernel) c4_B0c_sub_161_p9 c4_B0c_sub_161_p10) c4_B0c_sub_161_p11)))

private theorem c4_B0c_sub_162_p0 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230645678081590315816849506304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14469386 14469386) (.lf 15752493 15968371)) (.spT (.lf 14459887 14459887) (.lf 15744805 15960683))) (.lf 21479683 21479683)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_162_p1 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230645678081590315816849506304, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14450433 14450433) (.lf 15739269 15951644)) (.spT (.lf 14441023 14441023) (.lf 15731602 15943977))) (.lf 21469228 21469228)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_162_p2 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27091724 27091724) (.lf 29661044 30099984)) (.spT (.lf 27088032 27088032) (.lf 29661044 30085508))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_162_p3 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230800420586500988351211896832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14431657 14431657) (.lf 15723921 15928698)) (.spT (.lf 14422334 14422334) (.lf 15708595 15928698))) (.lf 21458979 21458979)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_162_p4 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230800420586500988351211896832, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14413056 14413056) (.lf 15708550 15913372)) (.spT (.lf 14403821 14403821) (.lf 15700895 15913372))) (.lf 21448937 21448937)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_162_p5 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27084571 27084571) (.lf 29661030 30085455)) (.spT (.lf 27081340 27081340) (.lf 29661030 30085455))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_162_p6 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423230955163091411660885574287360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14394629 14394629) (.lf 15685588 15897561)) (.spT (.lf 14385481 14385481) (.lf 15677937 15889909))) (.lf 21439098 21439098)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_162_p7 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230955163091411660885574287360, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14376376 14376376) (.lf 15670240 15883649)) (.spT (.lf 14367313 14367313) (.lf 15670240 15876005))) (.lf 21429462 21429462)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_162_p8 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27078337 27078337) (.lf 29664657 30091741)) (.spT (.lf 27075561 27075561) (.lf 29664657 30091741))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_162_p9 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231109905596322333419936677888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14358293 14358293) (.lf 15659396 15865805)) (.spT (.lf 14349315 14349315) (.lf 15651757 15858166))) (.lf 21420027 21420027)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_162_p10 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231109905596322333419936677888, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14340380 14340380) (.lf 15644134 15850585)) (.spT (.lf 14331487 14331487) (.lf 15636502 15842954))) (.lf 21410792 21410792)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_162_p11 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27073010 27073010) (.lf 29668160 30091711)) (.spT (.lf 27070684 27070684) (.lf 29668160 30091711))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_162 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14469386 14469386) (.lf 15752493 15968371)) (.spT (.lf 14459887 14459887) (.lf 15744805 15960683))) (.lf 21479683 21479683)) (.spT (.spC (.spT (.lf 14450433 14450433) (.lf 15739269 15951644)) (.spT (.lf 14441023 14441023) (.lf 15731602 15943977))) (.lf 21469228 21469228))) (.spC (.spT (.lf 27091724 27091724) (.lf 29661044 30099984)) (.spT (.lf 27088032 27088032) (.lf 29661044 30085508)))) (.spT (.spC (.spT (.spC (.spT (.lf 14431657 14431657) (.lf 15723921 15928698)) (.spT (.lf 14422334 14422334) (.lf 15708595 15928698))) (.lf 21458979 21458979)) (.spT (.spC (.spT (.lf 14413056 14413056) (.lf 15708550 15913372)) (.spT (.lf 14403821 14403821) (.lf 15700895 15913372))) (.lf 21448937 21448937))) (.spC (.spT (.lf 27084571 27084571) (.lf 29661030 30085455)) (.spT (.lf 27081340 27081340) (.lf 29661030 30085455))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14394629 14394629) (.lf 15685588 15897561)) (.spT (.lf 14385481 14385481) (.lf 15677937 15889909))) (.lf 21439098 21439098)) (.spT (.spC (.spT (.lf 14376376 14376376) (.lf 15670240 15883649)) (.spT (.lf 14367313 14367313) (.lf 15670240 15876005))) (.lf 21429462 21429462))) (.spC (.spT (.lf 27078337 27078337) (.lf 29664657 30091741)) (.spT (.lf 27075561 27075561) (.lf 29664657 30091741)))) (.spT (.spC (.spT (.spC (.spT (.lf 14358293 14358293) (.lf 15659396 15865805)) (.spT (.lf 14349315 14349315) (.lf 15651757 15858166))) (.lf 21420027 21420027)) (.spT (.spC (.spT (.lf 14340380 14340380) (.lf 15644134 15850585)) (.spT (.lf 14331487 14331487) (.lf 15636502 15842954))) (.lf 21410792 21410792))) (.spC (.spT (.lf 27073010 27073010) (.lf 29668160 30091711)) (.spT (.lf 27070684 27070684) (.lf 29668160 30091711)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230645678081590315816849506304, 0, true⟩) (by decide +kernel) c4_B0c_sub_162_p0 c4_B0c_sub_162_p1) c4_B0c_sub_162_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230800420586500988351211896832, 0, true⟩) (by decide +kernel) c4_B0c_sub_162_p3 c4_B0c_sub_162_p4) c4_B0c_sub_162_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230955163091411660885574287360, 0, true⟩) (by decide +kernel) c4_B0c_sub_162_p6 c4_B0c_sub_162_p7) c4_B0c_sub_162_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231109905596322333419936677888, 0, true⟩) (by decide +kernel) c4_B0c_sub_162_p9 c4_B0c_sub_162_p10) c4_B0c_sub_162_p11)))

private theorem c4_B0c_sub_163_p0 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231264648101233005954299068416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14322635 14322635) (.lf 15628867 15830535)) (.spT (.lf 14313826 14313826) (.lf 15621236 15822904))) (.lf 21401756 21401756)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_163_p1 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231264648101233005954299068416, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14305058 14305058) (.lf 15613620 15815330)) (.spT (.lf 14296331 14296331) (.lf 15605996 15807706))) (.lf 21392916 21392916)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_163_p2 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27068580 27068580) (.lf 29682654 30097933)) (.spT (.lf 27066698 27066698) (.lf 29682654 30097933))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_163_p3 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231419390606143678488661458944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14287646 14287646) (.lf 15598379 15800148)) (.spT (.lf 14279002 14279002) (.lf 15590759 15784908))) (.lf 21384272 21384272)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_163_p4 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231419390606143678488661458944, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14270399 14270399) (.lf 15585235 15785652)) (.spT (.lf 14261836 14261836) (.lf 15577636 15778053))) (.lf 21375823 21375823)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_163_p5 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27065035 27065035) (.lf 29682661 30097894)) (.spT (.lf 27063591 27063591) (.lf 29682661 30097894))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_163_p6 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231574133111054351023023849472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14253315 14253315) (.lf 15570030 15770506)) (.spT (.lf 14244833 14244833) (.lf 15562435 15762910))) (.lf 21367566 21367566)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_163_p7 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231574133111054351023023849472, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14236392 14236392) (.lf 15554832 15755325)) (.spT (.lf 14227991 14227991) (.lf 15547241 15747734))) (.lf 21359501 21359501)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_163_p8 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27062364 27062364) (.lf 29697140 30097841)) (.spT (.lf 27061353 27061353) (.lf 29697140 30097841))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_163_p9 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231728875615965023557386240000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14219630 14219630) (.lf 15539627 15737405)) (.spT (.lf 14211309 14211309) (.lf 15532043 15729821))) (.lf 21351627 21351627)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_163_p10 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231728875615965023557386240000, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14203028 14203028) (.lf 15524444 15722239)) (.spT (.lf 14194786 14194786) (.lf 15516864 15714659))) (.lf 21343942 21343942)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_163_p11 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27060556 27060556) (.lf 29697140 30100591)) (.spT (.lf 27059973 27059973) (.lf 29697140 30100591))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_163 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14322635 14322635) (.lf 15628867 15830535)) (.spT (.lf 14313826 14313826) (.lf 15621236 15822904))) (.lf 21401756 21401756)) (.spT (.spC (.spT (.lf 14305058 14305058) (.lf 15613620 15815330)) (.spT (.lf 14296331 14296331) (.lf 15605996 15807706))) (.lf 21392916 21392916))) (.spC (.spT (.lf 27068580 27068580) (.lf 29682654 30097933)) (.spT (.lf 27066698 27066698) (.lf 29682654 30097933)))) (.spT (.spC (.spT (.spC (.spT (.lf 14287646 14287646) (.lf 15598379 15800148)) (.spT (.lf 14279002 14279002) (.lf 15590759 15784908))) (.lf 21384272 21384272)) (.spT (.spC (.spT (.lf 14270399 14270399) (.lf 15585235 15785652)) (.spT (.lf 14261836 14261836) (.lf 15577636 15778053))) (.lf 21375823 21375823))) (.spC (.spT (.lf 27065035 27065035) (.lf 29682661 30097894)) (.spT (.lf 27063591 27063591) (.lf 29682661 30097894))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14253315 14253315) (.lf 15570030 15770506)) (.spT (.lf 14244833 14244833) (.lf 15562435 15762910))) (.lf 21367566 21367566)) (.spT (.spC (.spT (.lf 14236392 14236392) (.lf 15554832 15755325)) (.spT (.lf 14227991 14227991) (.lf 15547241 15747734))) (.lf 21359501 21359501))) (.spC (.spT (.lf 27062364 27062364) (.lf 29697140 30097841)) (.spT (.lf 27061353 27061353) (.lf 29697140 30097841)))) (.spT (.spC (.spT (.spC (.spT (.lf 14219630 14219630) (.lf 15539627 15737405)) (.spT (.lf 14211309 14211309) (.lf 15532043 15729821))) (.lf 21351627 21351627)) (.spT (.spC (.spT (.lf 14203028 14203028) (.lf 15524444 15722239)) (.spT (.lf 14194786 14194786) (.lf 15516864 15714659))) (.lf 21343942 21343942))) (.spC (.spT (.lf 27060556 27060556) (.lf 29697140 30100591)) (.spT (.lf 27059973 27059973) (.lf 29697140 30100591)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231264648101233005954299068416, 0, true⟩) (by decide +kernel) c4_B0c_sub_163_p0 c4_B0c_sub_163_p1) c4_B0c_sub_163_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231419390606143678488661458944, 0, true⟩) (by decide +kernel) c4_B0c_sub_163_p3 c4_B0c_sub_163_p4) c4_B0c_sub_163_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231574133111054351023023849472, 0, true⟩) (by decide +kernel) c4_B0c_sub_163_p6 c4_B0c_sub_163_p7) c4_B0c_sub_163_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231728875615965023557386240000, 0, true⟩) (by decide +kernel) c4_B0c_sub_163_p9 c4_B0c_sub_163_p10) c4_B0c_sub_163_p11)))

private theorem c4_B0c_sub_164_p0 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231883618120875696091748630528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14186583 14186583) (.lf 15509265 15707133)) (.spT (.lf 14178420 14178420) (.lf 15501692 15699560))) (.lf 21336445 21336445)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_164_p1 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231883618120875696091748630528, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14170296 14170296) (.lf 15488558 15686425)) (.spT (.lf 14162210 14162210) (.lf 15488558 15678870))) (.lf 21329134 21329134)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_164_p2 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27059603 27059603) (.lf 29703939 30107345)) (.spT (.lf 27059443 27059443) (.lf 29718464 30092819))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_164_p3 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14154164 14154164) (.lf 15483023 15678082)) (.spT (.lf 14146156 14146156) (.lf 15475460 15670519))) (.lf 21322009 21322009)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_164_p4 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14138186 14138186) (.lf 15469905 15660177)) (.spT (.lf 14130255 14130255) (.lf 15462358 15652631))) (.lf 21315069 21315069)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_164_p5 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27059493 27059493) (.lf 29718464 30092819)) (.spT (.lf 27059752 27059752) (.lf 29718464 30121870))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_164_p6 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14122362 14122362) (.lf 15454812 15645143)) (.spT (.lf 14114507 14114507) (.lf 15447270 15637600))) (.lf 21308312 21308312)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_164_p7 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14106690 14106690) (.lf 15439734 15628695)) (.spT (.lf 14098911 14098911) (.lf 15432195 15621156))) (.lf 21301737 21301737)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_164_p8 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27060218 27060218) (.lf 29718478 30107320)) (.spT (.lf 27060890 27060890) (.lf 29732997 30121838))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_164_p9 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14091169 14091169) (.lf 15432199 15618383)) (.spT (.lf 14083465 14083465) (.lf 15424664 15610848))) (.lf 21295343 21295343)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_164_p10 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14075798 14075798) (.lf 15417132 15603334)) (.spT (.lf 14068168 14068168) (.lf 15409601 15595802))) (.lf 21289129 21289129)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_164_p11 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27061768 27061768) (.lf 29732997 30110114)) (.spT (.lf 27062849 27062849) (.lf 29747515 30124632))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_164 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14186583 14186583) (.lf 15509265 15707133)) (.spT (.lf 14178420 14178420) (.lf 15501692 15699560))) (.lf 21336445 21336445)) (.spT (.spC (.spT (.lf 14170296 14170296) (.lf 15488558 15686425)) (.spT (.lf 14162210 14162210) (.lf 15488558 15678870))) (.lf 21329134 21329134))) (.spC (.spT (.lf 27059603 27059603) (.lf 29703939 30107345)) (.spT (.lf 27059443 27059443) (.lf 29718464 30092819)))) (.spT (.spC (.spT (.spC (.spT (.lf 14154164 14154164) (.lf 15483023 15678082)) (.spT (.lf 14146156 14146156) (.lf 15475460 15670519))) (.lf 21322009 21322009)) (.spT (.spC (.spT (.lf 14138186 14138186) (.lf 15469905 15660177)) (.spT (.lf 14130255 14130255) (.lf 15462358 15652631))) (.lf 21315069 21315069))) (.spC (.spT (.lf 27059493 27059493) (.lf 29718464 30092819)) (.spT (.lf 27059752 27059752) (.lf 29718464 30121870))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14122362 14122362) (.lf 15454812 15645143)) (.spT (.lf 14114507 14114507) (.lf 15447270 15637600))) (.lf 21308312 21308312)) (.spT (.spC (.spT (.lf 14106690 14106690) (.lf 15439734 15628695)) (.spT (.lf 14098911 14098911) (.lf 15432195 15621156))) (.lf 21301737 21301737))) (.spC (.spT (.lf 27060218 27060218) (.lf 29718478 30107320)) (.spT (.lf 27060890 27060890) (.lf 29732997 30121838)))) (.spT (.spC (.spT (.spC (.spT (.lf 14091169 14091169) (.lf 15432199 15618383)) (.spT (.lf 14083465 14083465) (.lf 15424664 15610848))) (.lf 21295343 21295343)) (.spT (.spC (.spT (.lf 14075798 14075798) (.lf 15417132 15603334)) (.spT (.lf 14068168 14068168) (.lf 15409601 15595802))) (.lf 21289129 21289129))) (.spC (.spT (.lf 27061768 27061768) (.lf 29732997 30110114)) (.spT (.lf 27062849 27062849) (.lf 29747515 30124632)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231883618120875696091748630528, 0, true⟩) (by decide +kernel) c4_B0c_sub_164_p0 c4_B0c_sub_164_p1) c4_B0c_sub_164_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩) (by decide +kernel) c4_B0c_sub_164_p3 c4_B0c_sub_164_p4) c4_B0c_sub_164_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩) (by decide +kernel) c4_B0c_sub_164_p6 c4_B0c_sub_164_p7) c4_B0c_sub_164_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩) (by decide +kernel) c4_B0c_sub_164_p9 c4_B0c_sub_164_p10) c4_B0c_sub_164_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14627564 14627564) (.lf 15892078 16127599)) (.spT (.lf 14617328 14617328) (.lf 15884325 16112095))) (.lf 21570963 21570963)) (.spT (.spC (.spT (.lf 14607140 14607140) (.lf 15876528 16104345)) (.spT (.lf 14596999 14596999) (.lf 15868783 16088856))) (.lf 21558795 21558795))) (.spC (.spT (.lf 27129781 27129781) (.lf 29653617 30112095)) (.spT (.lf 27124181 27124181) (.lf 29653617 30112095)))) (.spT (.spC (.spT (.spC (.spT (.lf 14586905 14586905) (.lf 15861076 16084869)) (.spT (.lf 14576858 14576858) (.lf 15845579 16069373))) (.lf 21546847 21546847)) (.spT (.spC (.spT (.lf 14566858 14566858) (.lf 15837770 16061645)) (.spT (.lf 14556905 14556905) (.lf 15830037 16053912))) (.lf 21535117 21535117))) (.spC (.spT (.lf 27118824 27118824) (.lf 29668061 30114702)) (.spT (.lf 27113711 27113711) (.lf 29668061 30114702))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14546997 14546997) (.lf 15822315 16046260)) (.spT (.lf 14537136 14537136) (.lf 15814586 16038531))) (.lf 21523604 21523604)) (.spT (.spC (.spT (.lf 14527321 14527321) (.lf 15809161 16020271)) (.spT (.lf 14517552 14517552) (.lf 15793737 16012559))) (.lf 21512305 21512305))) (.spC (.spT (.lf 27108838 27108838) (.lf 29653589 30100191)) (.spT (.lf 27104205 27104205) (.lf 29653589 30100191)))) (.spT (.spC (.spT (.spC (.spT (.lf 14507829 14507829) (.lf 15786025 16004970)) (.spT (.lf 14498150 14498150) (.lf 15778321 15997266))) (.lf 21501220 21501220)) (.spT (.spC (.spT (.lf 14488517 14488517) (.lf 15770549 15989521)) (.spT (.lf 14478929 14478929) (.lf 15762852 15981825))) (.lf 21490346 21490346))) (.spC (.spT (.lf 27099809 27099809) (.lf 29661058 30100021)) (.spT (.lf 27095649 27095649) (.lf 29661058 30100021)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14469386 14469386) (.lf 15752493 15968371)) (.spT (.lf 14459887 14459887) (.lf 15744805 15960683))) (.lf 21479683 21479683)) (.spT (.spC (.spT (.lf 14450433 14450433) (.lf 15739269 15951644)) (.spT (.lf 14441023 14441023) (.lf 15731602 15943977))) (.lf 21469228 21469228))) (.spC (.spT (.lf 27091724 27091724) (.lf 29661044 30099984)) (.spT (.lf 27088032 27088032) (.lf 29661044 30085508)))) (.spT (.spC (.spT (.spC (.spT (.lf 14431657 14431657) (.lf 15723921 15928698)) (.spT (.lf 14422334 14422334) (.lf 15708595 15928698))) (.lf 21458979 21458979)) (.spT (.spC (.spT (.lf 14413056 14413056) (.lf 15708550 15913372)) (.spT (.lf 14403821 14403821) (.lf 15700895 15913372))) (.lf 21448937 21448937))) (.spC (.spT (.lf 27084571 27084571) (.lf 29661030 30085455)) (.spT (.lf 27081340 27081340) (.lf 29661030 30085455))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14394629 14394629) (.lf 15685588 15897561)) (.spT (.lf 14385481 14385481) (.lf 15677937 15889909))) (.lf 21439098 21439098)) (.spT (.spC (.spT (.lf 14376376 14376376) (.lf 15670240 15883649)) (.spT (.lf 14367313 14367313) (.lf 15670240 15876005))) (.lf 21429462 21429462))) (.spC (.spT (.lf 27078337 27078337) (.lf 29664657 30091741)) (.spT (.lf 27075561 27075561) (.lf 29664657 30091741)))) (.spT (.spC (.spT (.spC (.spT (.lf 14358293 14358293) (.lf 15659396 15865805)) (.spT (.lf 14349315 14349315) (.lf 15651757 15858166))) (.lf 21420027 21420027)) (.spT (.spC (.spT (.lf 14340380 14340380) (.lf 15644134 15850585)) (.spT (.lf 14331487 14331487) (.lf 15636502 15842954))) (.lf 21410792 21410792))) (.spC (.spT (.lf 27073010 27073010) (.lf 29668160 30091711)) (.spT (.lf 27070684 27070684) (.lf 29668160 30091711)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14322635 14322635) (.lf 15628867 15830535)) (.spT (.lf 14313826 14313826) (.lf 15621236 15822904))) (.lf 21401756 21401756)) (.spT (.spC (.spT (.lf 14305058 14305058) (.lf 15613620 15815330)) (.spT (.lf 14296331 14296331) (.lf 15605996 15807706))) (.lf 21392916 21392916))) (.spC (.spT (.lf 27068580 27068580) (.lf 29682654 30097933)) (.spT (.lf 27066698 27066698) (.lf 29682654 30097933)))) (.spT (.spC (.spT (.spC (.spT (.lf 14287646 14287646) (.lf 15598379 15800148)) (.spT (.lf 14279002 14279002) (.lf 15590759 15784908))) (.lf 21384272 21384272)) (.spT (.spC (.spT (.lf 14270399 14270399) (.lf 15585235 15785652)) (.spT (.lf 14261836 14261836) (.lf 15577636 15778053))) (.lf 21375823 21375823))) (.spC (.spT (.lf 27065035 27065035) (.lf 29682661 30097894)) (.spT (.lf 27063591 27063591) (.lf 29682661 30097894))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14253315 14253315) (.lf 15570030 15770506)) (.spT (.lf 14244833 14244833) (.lf 15562435 15762910))) (.lf 21367566 21367566)) (.spT (.spC (.spT (.lf 14236392 14236392) (.lf 15554832 15755325)) (.spT (.lf 14227991 14227991) (.lf 15547241 15747734))) (.lf 21359501 21359501))) (.spC (.spT (.lf 27062364 27062364) (.lf 29697140 30097841)) (.spT (.lf 27061353 27061353) (.lf 29697140 30097841)))) (.spT (.spC (.spT (.spC (.spT (.lf 14219630 14219630) (.lf 15539627 15737405)) (.spT (.lf 14211309 14211309) (.lf 15532043 15729821))) (.lf 21351627 21351627)) (.spT (.spC (.spT (.lf 14203028 14203028) (.lf 15524444 15722239)) (.spT (.lf 14194786 14194786) (.lf 15516864 15714659))) (.lf 21343942 21343942))) (.spC (.spT (.lf 27060556 27060556) (.lf 29697140 30100591)) (.spT (.lf 27059973 27059973) (.lf 29697140 30100591)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14186583 14186583) (.lf 15509265 15707133)) (.spT (.lf 14178420 14178420) (.lf 15501692 15699560))) (.lf 21336445 21336445)) (.spT (.spC (.spT (.lf 14170296 14170296) (.lf 15488558 15686425)) (.spT (.lf 14162210 14162210) (.lf 15488558 15678870))) (.lf 21329134 21329134))) (.spC (.spT (.lf 27059603 27059603) (.lf 29703939 30107345)) (.spT (.lf 27059443 27059443) (.lf 29718464 30092819)))) (.spT (.spC (.spT (.spC (.spT (.lf 14154164 14154164) (.lf 15483023 15678082)) (.spT (.lf 14146156 14146156) (.lf 15475460 15670519))) (.lf 21322009 21322009)) (.spT (.spC (.spT (.lf 14138186 14138186) (.lf 15469905 15660177)) (.spT (.lf 14130255 14130255) (.lf 15462358 15652631))) (.lf 21315069 21315069))) (.spC (.spT (.lf 27059493 27059493) (.lf 29718464 30092819)) (.spT (.lf 27059752 27059752) (.lf 29718464 30121870))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14122362 14122362) (.lf 15454812 15645143)) (.spT (.lf 14114507 14114507) (.lf 15447270 15637600))) (.lf 21308312 21308312)) (.spT (.spC (.spT (.lf 14106690 14106690) (.lf 15439734 15628695)) (.spT (.lf 14098911 14098911) (.lf 15432195 15621156))) (.lf 21301737 21301737))) (.spC (.spT (.lf 27060218 27060218) (.lf 29718478 30107320)) (.spT (.lf 27060890 27060890) (.lf 29732997 30121838)))) (.spT (.spC (.spT (.spC (.spT (.lf 14091169 14091169) (.lf 15432199 15618383)) (.spT (.lf 14083465 14083465) (.lf 15424664 15610848))) (.lf 21295343 21295343)) (.spT (.spC (.spT (.lf 14075798 14075798) (.lf 15417132 15603334)) (.spT (.lf 14068168 14068168) (.lf 15409601 15595802))) (.lf 21289129 21289129))) (.spC (.spT (.lf 27061768 27061768) (.lf 29732997 30110114)) (.spT (.lf 27062849 27062849) (.lf 29747515 30124632)))))) = true) :=
  ⟨c4_B0c_sub_161, c4_B0c_sub_162, c4_B0c_sub_163, c4_B0c_sub_164⟩
