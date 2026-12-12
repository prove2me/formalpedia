-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P04_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:37:44.547866+00:00
-- url     : https://prove2.me/submissions/39d03660-4bd3-433d-a5e7-12651fa861a2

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

private theorem c4_B0d_sub_74_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57714961 57714961) (.lf 61437147 64556502)) (.spT (.lf 57726030 57726030) (.lf 61437147 64586589))) (.lf 84216992 84216992)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_74_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57738324 57738324) (.lf 61466925 64580373)) (.spT (.lf 57751805 57751805) (.lf 61527186 64610504))) (.lf 84346544 84346544)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_74_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57766432 57766432) (.lf 61527068 64639801)) (.spT (.lf 57782169 57782169) (.lf 61557229 64669962))) (.lf 84479898 84479898)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_74_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57798981 57798981) (.lf 61607796 64693859)) (.spT (.lf 57816831 57816831) (.lf 61637878 64723941))) (.lf 84616788 84616788)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_74_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57835689 57835689) (.lf 61667902 64723457)) (.spT (.lf 57855522 57855522) (.lf 61698013 64753568))) (.lf 84756969 84756969)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_74_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57876299 57876299) (.lf 61728125 64807450)) (.spT (.lf 57897993 57897993) (.lf 61758295 64807450))) (.lf 84900213 84900213)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_74_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57920574 57920574) (.lf 61818724 64836600)) (.spT (.lf 57944016 57944016) (.lf 61818724 64897029))) (.lf 85046315 85046315)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_74_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57968292 57968292) (.lf 61848805 64885296)) (.spT (.lf 57993379 57993379) (.lf 61909323 64945814))) (.lf 85195084 85195084)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_74_p8 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58019252 58019252) (.lf 61927594 64968843)) (.spT (.lf 58045887 58045887) (.lf 61987952 65029201))) (.lf 85346344 85346344)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_74_p9 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58073263 58073263) (.lf 62048576 65028458)) (.spT (.lf 58101358 58101358) (.lf 62078799 65058682))) (.lf 85499932 85499932)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_74_p10 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58130151 58130151) (.lf 62109215 65118425)) (.spT (.lf 58159623 58159623) (.lf 62169750 65148693))) (.lf 85655699 85655699)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_74_p11 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58189755 58189755) (.lf 62200313 65172656)) (.spT (.lf 58220527 58220527) (.lf 62230640 65202983))) (.lf 85813506 85813506)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_74_p12 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58251922 58251922) (.lf 62291755 65262987)) (.spT (.lf 58283923 58283923) (.lf 62322127 65293359))) (.lf 85973224 85973224)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_74_p13 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58316512 58316512) (.lf 62383107 65347776)) (.spT (.lf 58349675 58349675) (.lf 62413538 65378206))) (.lf 86134735 86134735)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_74_p14 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58383395 58383395) (.lf 62444058 65407438)) (.spT (.lf 58417658 58417658) (.lf 62505038 65437928))) (.lf 86297928 86297928)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_74_p15 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58452449 58452449) (.lf 62566108 65498024)) (.spT (.lf 58487753 58487753) (.lf 62596643 65528559))) (.lf 86462700 86462700)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_74 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57714961 57714961) (.lf 61437147 64556502)) (.spT (.lf 57726030 57726030) (.lf 61437147 64586589))) (.lf 84216992 84216992)) (.spT (.spC (.spT (.lf 57738324 57738324) (.lf 61466925 64580373)) (.spT (.lf 57751805 57751805) (.lf 61527186 64610504))) (.lf 84346544 84346544))) (.spC (.spT (.spC (.spT (.lf 57766432 57766432) (.lf 61527068 64639801)) (.spT (.lf 57782169 57782169) (.lf 61557229 64669962))) (.lf 84479898 84479898)) (.spT (.spC (.spT (.lf 57798981 57798981) (.lf 61607796 64693859)) (.spT (.lf 57816831 57816831) (.lf 61637878 64723941))) (.lf 84616788 84616788)))) (.spC (.spC (.spT (.spC (.spT (.lf 57835689 57835689) (.lf 61667902 64723457)) (.spT (.lf 57855522 57855522) (.lf 61698013 64753568))) (.lf 84756969 84756969)) (.spT (.spC (.spT (.lf 57876299 57876299) (.lf 61728125 64807450)) (.spT (.lf 57897993 57897993) (.lf 61758295 64807450))) (.lf 84900213 84900213))) (.spC (.spT (.spC (.spT (.lf 57920574 57920574) (.lf 61818724 64836600)) (.spT (.lf 57944016 57944016) (.lf 61818724 64897029))) (.lf 85046315 85046315)) (.spT (.spC (.spT (.lf 57968292 57968292) (.lf 61848805 64885296)) (.spT (.lf 57993379 57993379) (.lf 61909323 64945814))) (.lf 85195084 85195084))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 58019252 58019252) (.lf 61927594 64968843)) (.spT (.lf 58045887 58045887) (.lf 61987952 65029201))) (.lf 85346344 85346344)) (.spT (.spC (.spT (.lf 58073263 58073263) (.lf 62048576 65028458)) (.spT (.lf 58101358 58101358) (.lf 62078799 65058682))) (.lf 85499932 85499932))) (.spC (.spT (.spC (.spT (.lf 58130151 58130151) (.lf 62109215 65118425)) (.spT (.lf 58159623 58159623) (.lf 62169750 65148693))) (.lf 85655699 85655699)) (.spT (.spC (.spT (.lf 58189755 58189755) (.lf 62200313 65172656)) (.spT (.lf 58220527 58220527) (.lf 62230640 65202983))) (.lf 85813506 85813506)))) (.spC (.spC (.spT (.spC (.spT (.lf 58251922 58251922) (.lf 62291755 65262987)) (.spT (.lf 58283923 58283923) (.lf 62322127 65293359))) (.lf 85973224 85973224)) (.spT (.spC (.spT (.lf 58316512 58316512) (.lf 62383107 65347776)) (.spT (.lf 58349675 58349675) (.lf 62413538 65378206))) (.lf 86134735 86134735))) (.spC (.spT (.spC (.spT (.lf 58383395 58383395) (.lf 62444058 65407438)) (.spT (.lf 58417658 58417658) (.lf 62505038 65437928))) (.lf 86297928 86297928)) (.spT (.spC (.spT (.lf 58452449 58452449) (.lf 62566108 65498024)) (.spT (.lf 58487753 58487753) (.lf 62596643 65528559))) (.lf 86462700 86462700)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) c4_B0d_sub_74_p0 c4_B0d_sub_74_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) c4_B0d_sub_74_p2 c4_B0d_sub_74_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) c4_B0d_sub_74_p4 c4_B0d_sub_74_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) c4_B0d_sub_74_p6 c4_B0d_sub_74_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) c4_B0d_sub_74_p8 c4_B0d_sub_74_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) c4_B0d_sub_74_p10 c4_B0d_sub_74_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) c4_B0d_sub_74_p12 c4_B0d_sub_74_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) c4_B0d_sub_74_p14 c4_B0d_sub_74_p15))))

private theorem c4_B0d_sub_75_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102755677 102755677) (.lf 108957299 116324646)) (.spT (.lf 102854290 102854290) (.lf 109116905 116431050))) (.lf 146942413 158021196)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_75_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102966349 102966349) (.lf 109276510 116562683)) (.spT (.lf 103090528 103090528) (.lf 109490150 116776322))) (.lf 147516968 158603568)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_75_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103225654 103225654) (.lf 109705365 116919096)) (.spT (.lf 103370688 103370688) (.lf 109866381 117080111))) (.lf 153727803 153727803)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_75_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103524709 103524709) (.lf 110134215 117212827)) (.spT (.lf 103686893 103686893) (.lf 110349953 117428565))) (.lf 154503789 154503789)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_75_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103856507 103856507) (.lf 110564165 117680659)) (.spT (.lf 104032894 104032894) (.lf 110780958 117843253))) (.lf 155300539 155300539)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_75_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104215462 104215462) (.lf 110996159 117995353)) (.spT (.lf 104403682 104403682) (.lf 111268476 118267669))) (.lf 156113623 156113623)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_75_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104597074 104597074) (.lf 111430593 118420700)) (.spT (.lf 104795207 104795207) (.lf 111758974 118749081))) (.lf 156939530 156939530)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_75_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104997689 104997689) (.lf 111975321 118935814)) (.spT (.lf 105204166 105204166) (.lf 112250580 119211073))) (.lf 157775462 157775462)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_75_p8 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105414315 105414315) (.lf 112524376 119475834)) (.spT (.lf 105627844 105627844) (.lf 112800985 119697121))) (.lf 158619171 158619171)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_75_p9 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105844485 105844485) (.lf 113110108 119940805)) (.spT (.lf 106063997 106063997) (.lf 113331458 120162156))) (.lf 159468845 159468845)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_75_p10 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106286155 106286155) (.lf 113662408 120428888)) (.spT (.lf 106510757 106510757) (.lf 113884839 120706927))) (.lf 160323017 160323017)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_75_p11 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106737617 106737617) (.lf 114137548 120954148)) (.spT (.lf 106966563 106966563) (.lf 114471609 121232533))) (.lf 161180492 161180492)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_75_p12 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107197439 107197439) (.lf 114663199 121424665)) (.spT (.lf 107430100 107430100) (.lf 115000774 121705978))) (.lf 162040301 162040301)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_75_p13 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107664415 107664415) (.lf 115255959 121977971)) (.spT (.lf 107900261 107900261) (.lf 115593623 122315635))) (.lf 162901649 162901649)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_75_p14 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108137525 108137525) (.lf 115876064 122532494)) (.spT (.lf 108376104 108376104) (.lf 116158827 122758704))) (.lf 163763891 163763891)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_75_p15 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108615902 108615902) (.lf 116443251 123089230)) (.spT (.lf 108856830 108856830) (.lf 116670790 123316769))) (.lf 164626499 164626499)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_75 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 102755677 102755677) (.lf 108957299 116324646)) (.spT (.lf 102854290 102854290) (.lf 109116905 116431050))) (.lf 146942413 158021196)) (.spT (.spC (.spT (.lf 102966349 102966349) (.lf 109276510 116562683)) (.spT (.lf 103090528 103090528) (.lf 109490150 116776322))) (.lf 147516968 158603568))) (.spC (.spT (.spC (.spT (.lf 103225654 103225654) (.lf 109705365 116919096)) (.spT (.lf 103370688 103370688) (.lf 109866381 117080111))) (.lf 153727803 153727803)) (.spT (.spC (.spT (.lf 103524709 103524709) (.lf 110134215 117212827)) (.spT (.lf 103686893 103686893) (.lf 110349953 117428565))) (.lf 154503789 154503789)))) (.spC (.spC (.spT (.spC (.spT (.lf 103856507 103856507) (.lf 110564165 117680659)) (.spT (.lf 104032894 104032894) (.lf 110780958 117843253))) (.lf 155300539 155300539)) (.spT (.spC (.spT (.lf 104215462 104215462) (.lf 110996159 117995353)) (.spT (.lf 104403682 104403682) (.lf 111268476 118267669))) (.lf 156113623 156113623))) (.spC (.spT (.spC (.spT (.lf 104597074 104597074) (.lf 111430593 118420700)) (.spT (.lf 104795207 104795207) (.lf 111758974 118749081))) (.lf 156939530 156939530)) (.spT (.spC (.spT (.lf 104997689 104997689) (.lf 111975321 118935814)) (.spT (.lf 105204166 105204166) (.lf 112250580 119211073))) (.lf 157775462 157775462))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 105414315 105414315) (.lf 112524376 119475834)) (.spT (.lf 105627844 105627844) (.lf 112800985 119697121))) (.lf 158619171 158619171)) (.spT (.spC (.spT (.lf 105844485 105844485) (.lf 113110108 119940805)) (.spT (.lf 106063997 106063997) (.lf 113331458 120162156))) (.lf 159468845 159468845))) (.spC (.spT (.spC (.spT (.lf 106286155 106286155) (.lf 113662408 120428888)) (.spT (.lf 106510757 106510757) (.lf 113884839 120706927))) (.lf 160323017 160323017)) (.spT (.spC (.spT (.lf 106737617 106737617) (.lf 114137548 120954148)) (.spT (.lf 106966563 106966563) (.lf 114471609 121232533))) (.lf 161180492 161180492)))) (.spC (.spC (.spT (.spC (.spT (.lf 107197439 107197439) (.lf 114663199 121424665)) (.spT (.lf 107430100 107430100) (.lf 115000774 121705978))) (.lf 162040301 162040301)) (.spT (.spC (.spT (.lf 107664415 107664415) (.lf 115255959 121977971)) (.spT (.lf 107900261 107900261) (.lf 115593623 122315635))) (.lf 162901649 162901649))) (.spC (.spT (.spC (.spT (.lf 108137525 108137525) (.lf 115876064 122532494)) (.spT (.lf 108376104 108376104) (.lf 116158827 122758704))) (.lf 163763891 163763891)) (.spT (.spC (.spT (.lf 108615902 108615902) (.lf 116443251 123089230)) (.spT (.lf 108856830 108856830) (.lf 116670790 123316769))) (.lf 164626499 164626499)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B0d_sub_75_p0 c4_B0d_sub_75_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B0d_sub_75_p2 c4_B0d_sub_75_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) c4_B0d_sub_75_p4 c4_B0d_sub_75_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) c4_B0d_sub_75_p6 c4_B0d_sub_75_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) c4_B0d_sub_75_p8 c4_B0d_sub_75_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) c4_B0d_sub_75_p10 c4_B0d_sub_75_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) c4_B0d_sub_75_p12 c4_B0d_sub_75_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) c4_B0d_sub_75_p14 c4_B0d_sub_75_p15))))

private theorem c4_B0d_sub_76_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 191829551 191829551) (.lf 202796914 220761261)) (.spT (.lf 192939199 192939199) (.lf 204184576 221851567))) (.spC (.lf 278178541 307123041) (.lf 278178541 307123041))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_76_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 194072452 194072452) (.lf 205488673 223258486)) (.spT (.lf 195222957 195222957) (.lf 206695064 224565410))) (.spC (.lf 282146656 311053249) (.lf 282146656 311053249))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_76_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 196385856 196385856) (.lf 208113858 225791021)) (.spT (.lf 197557403 197557403) (.lf 209540692 227217855))) (.spC (.lf 286031046 314896396) (.lf 286031046 314896396))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_76_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 198734696 198734696) (.lf 210874327 228559756)) (.spT (.lf 199915473 199915473) (.lf 212114764 229800193))) (.spC (.lf 290109168 318935561) (.lf 290109168 318935561))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_76_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 201097969 201097969) (.lf 213692141 231175445)) (.spT (.lf 202280804 202280804) (.lf 214949153 232222956))) (.spC (.lf 293985760 322758900) (.lf 293985760 322758900))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_76_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 203462900 203462900) (.lf 216423702 233838866)) (.spT (.lf 204643415 204643415) (.lf 217696783 235111947))) (.spC (.lf 297743690 326593004) (.lf 297743690 326593004))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_76_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 205821697 205821697) (.lf 218967582 236270680)) (.spT (.lf 206997246 206997246) (.lf 220365705 237668803))) (.lf 301835252 330514531)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_76_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 208169679 208169679) (.lf 221763828 238999782)) (.spT (.lf 209338713 209338713) (.lf 223070884 240306838))) (.lf 305689730 334447140)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_76 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 191829551 191829551) (.lf 202796914 220761261)) (.spT (.lf 192939199 192939199) (.lf 204184576 221851567))) (.spC (.lf 278178541 307123041) (.lf 278178541 307123041))) (.spT (.spC (.spT (.lf 194072452 194072452) (.lf 205488673 223258486)) (.spT (.lf 195222957 195222957) (.lf 206695064 224565410))) (.spC (.lf 282146656 311053249) (.lf 282146656 311053249)))) (.spC (.spT (.spC (.spT (.lf 196385856 196385856) (.lf 208113858 225791021)) (.spT (.lf 197557403 197557403) (.lf 209540692 227217855))) (.spC (.lf 286031046 314896396) (.lf 286031046 314896396))) (.spT (.spC (.spT (.lf 198734696 198734696) (.lf 210874327 228559756)) (.spT (.lf 199915473 199915473) (.lf 212114764 229800193))) (.spC (.lf 290109168 318935561) (.lf 290109168 318935561))))) (.spC (.spC (.spT (.spC (.spT (.lf 201097969 201097969) (.lf 213692141 231175445)) (.spT (.lf 202280804 202280804) (.lf 214949153 232222956))) (.spC (.lf 293985760 322758900) (.lf 293985760 322758900))) (.spT (.spC (.spT (.lf 203462900 203462900) (.lf 216423702 233838866)) (.spT (.lf 204643415 204643415) (.lf 217696783 235111947))) (.spC (.lf 297743690 326593004) (.lf 297743690 326593004)))) (.spC (.spT (.spC (.spT (.lf 205821697 205821697) (.lf 218967582 236270680)) (.spT (.lf 206997246 206997246) (.lf 220365705 237668803))) (.lf 301835252 330514531)) (.spT (.spC (.spT (.lf 208169679 208169679) (.lf 221763828 238999782)) (.spT (.lf 209338713 209338713) (.lf 223070884 240306838))) (.lf 305689730 334447140))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) c4_B0d_sub_76_p0 c4_B0d_sub_76_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) c4_B0d_sub_76_p2 c4_B0d_sub_76_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) c4_B0d_sub_76_p4 c4_B0d_sub_76_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B0d_sub_76_p6 c4_B0d_sub_76_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57714961 57714961) (.lf 61437147 64556502)) (.spT (.lf 57726030 57726030) (.lf 61437147 64586589))) (.lf 84216992 84216992)) (.spT (.spC (.spT (.lf 57738324 57738324) (.lf 61466925 64580373)) (.spT (.lf 57751805 57751805) (.lf 61527186 64610504))) (.lf 84346544 84346544))) (.spC (.spT (.spC (.spT (.lf 57766432 57766432) (.lf 61527068 64639801)) (.spT (.lf 57782169 57782169) (.lf 61557229 64669962))) (.lf 84479898 84479898)) (.spT (.spC (.spT (.lf 57798981 57798981) (.lf 61607796 64693859)) (.spT (.lf 57816831 57816831) (.lf 61637878 64723941))) (.lf 84616788 84616788)))) (.spC (.spC (.spT (.spC (.spT (.lf 57835689 57835689) (.lf 61667902 64723457)) (.spT (.lf 57855522 57855522) (.lf 61698013 64753568))) (.lf 84756969 84756969)) (.spT (.spC (.spT (.lf 57876299 57876299) (.lf 61728125 64807450)) (.spT (.lf 57897993 57897993) (.lf 61758295 64807450))) (.lf 84900213 84900213))) (.spC (.spT (.spC (.spT (.lf 57920574 57920574) (.lf 61818724 64836600)) (.spT (.lf 57944016 57944016) (.lf 61818724 64897029))) (.lf 85046315 85046315)) (.spT (.spC (.spT (.lf 57968292 57968292) (.lf 61848805 64885296)) (.spT (.lf 57993379 57993379) (.lf 61909323 64945814))) (.lf 85195084 85195084))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 58019252 58019252) (.lf 61927594 64968843)) (.spT (.lf 58045887 58045887) (.lf 61987952 65029201))) (.lf 85346344 85346344)) (.spT (.spC (.spT (.lf 58073263 58073263) (.lf 62048576 65028458)) (.spT (.lf 58101358 58101358) (.lf 62078799 65058682))) (.lf 85499932 85499932))) (.spC (.spT (.spC (.spT (.lf 58130151 58130151) (.lf 62109215 65118425)) (.spT (.lf 58159623 58159623) (.lf 62169750 65148693))) (.lf 85655699 85655699)) (.spT (.spC (.spT (.lf 58189755 58189755) (.lf 62200313 65172656)) (.spT (.lf 58220527 58220527) (.lf 62230640 65202983))) (.lf 85813506 85813506)))) (.spC (.spC (.spT (.spC (.spT (.lf 58251922 58251922) (.lf 62291755 65262987)) (.spT (.lf 58283923 58283923) (.lf 62322127 65293359))) (.lf 85973224 85973224)) (.spT (.spC (.spT (.lf 58316512 58316512) (.lf 62383107 65347776)) (.spT (.lf 58349675 58349675) (.lf 62413538 65378206))) (.lf 86134735 86134735))) (.spC (.spT (.spC (.spT (.lf 58383395 58383395) (.lf 62444058 65407438)) (.spT (.lf 58417658 58417658) (.lf 62505038 65437928))) (.lf 86297928 86297928)) (.spT (.spC (.spT (.lf 58452449 58452449) (.lf 62566108 65498024)) (.spT (.lf 58487753 58487753) (.lf 62596643 65528559))) (.lf 86462700 86462700)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 102755677 102755677) (.lf 108957299 116324646)) (.spT (.lf 102854290 102854290) (.lf 109116905 116431050))) (.lf 146942413 158021196)) (.spT (.spC (.spT (.lf 102966349 102966349) (.lf 109276510 116562683)) (.spT (.lf 103090528 103090528) (.lf 109490150 116776322))) (.lf 147516968 158603568))) (.spC (.spT (.spC (.spT (.lf 103225654 103225654) (.lf 109705365 116919096)) (.spT (.lf 103370688 103370688) (.lf 109866381 117080111))) (.lf 153727803 153727803)) (.spT (.spC (.spT (.lf 103524709 103524709) (.lf 110134215 117212827)) (.spT (.lf 103686893 103686893) (.lf 110349953 117428565))) (.lf 154503789 154503789)))) (.spC (.spC (.spT (.spC (.spT (.lf 103856507 103856507) (.lf 110564165 117680659)) (.spT (.lf 104032894 104032894) (.lf 110780958 117843253))) (.lf 155300539 155300539)) (.spT (.spC (.spT (.lf 104215462 104215462) (.lf 110996159 117995353)) (.spT (.lf 104403682 104403682) (.lf 111268476 118267669))) (.lf 156113623 156113623))) (.spC (.spT (.spC (.spT (.lf 104597074 104597074) (.lf 111430593 118420700)) (.spT (.lf 104795207 104795207) (.lf 111758974 118749081))) (.lf 156939530 156939530)) (.spT (.spC (.spT (.lf 104997689 104997689) (.lf 111975321 118935814)) (.spT (.lf 105204166 105204166) (.lf 112250580 119211073))) (.lf 157775462 157775462))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 105414315 105414315) (.lf 112524376 119475834)) (.spT (.lf 105627844 105627844) (.lf 112800985 119697121))) (.lf 158619171 158619171)) (.spT (.spC (.spT (.lf 105844485 105844485) (.lf 113110108 119940805)) (.spT (.lf 106063997 106063997) (.lf 113331458 120162156))) (.lf 159468845 159468845))) (.spC (.spT (.spC (.spT (.lf 106286155 106286155) (.lf 113662408 120428888)) (.spT (.lf 106510757 106510757) (.lf 113884839 120706927))) (.lf 160323017 160323017)) (.spT (.spC (.spT (.lf 106737617 106737617) (.lf 114137548 120954148)) (.spT (.lf 106966563 106966563) (.lf 114471609 121232533))) (.lf 161180492 161180492)))) (.spC (.spC (.spT (.spC (.spT (.lf 107197439 107197439) (.lf 114663199 121424665)) (.spT (.lf 107430100 107430100) (.lf 115000774 121705978))) (.lf 162040301 162040301)) (.spT (.spC (.spT (.lf 107664415 107664415) (.lf 115255959 121977971)) (.spT (.lf 107900261 107900261) (.lf 115593623 122315635))) (.lf 162901649 162901649))) (.spC (.spT (.spC (.spT (.lf 108137525 108137525) (.lf 115876064 122532494)) (.spT (.lf 108376104 108376104) (.lf 116158827 122758704))) (.lf 163763891 163763891)) (.spT (.spC (.spT (.lf 108615902 108615902) (.lf 116443251 123089230)) (.spT (.lf 108856830 108856830) (.lf 116670790 123316769))) (.lf 164626499 164626499)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 191829551 191829551) (.lf 202796914 220761261)) (.spT (.lf 192939199 192939199) (.lf 204184576 221851567))) (.spC (.lf 278178541 307123041) (.lf 278178541 307123041))) (.spT (.spC (.spT (.lf 194072452 194072452) (.lf 205488673 223258486)) (.spT (.lf 195222957 195222957) (.lf 206695064 224565410))) (.spC (.lf 282146656 311053249) (.lf 282146656 311053249)))) (.spC (.spT (.spC (.spT (.lf 196385856 196385856) (.lf 208113858 225791021)) (.spT (.lf 197557403 197557403) (.lf 209540692 227217855))) (.spC (.lf 286031046 314896396) (.lf 286031046 314896396))) (.spT (.spC (.spT (.lf 198734696 198734696) (.lf 210874327 228559756)) (.spT (.lf 199915473 199915473) (.lf 212114764 229800193))) (.spC (.lf 290109168 318935561) (.lf 290109168 318935561))))) (.spC (.spC (.spT (.spC (.spT (.lf 201097969 201097969) (.lf 213692141 231175445)) (.spT (.lf 202280804 202280804) (.lf 214949153 232222956))) (.spC (.lf 293985760 322758900) (.lf 293985760 322758900))) (.spT (.spC (.spT (.lf 203462900 203462900) (.lf 216423702 233838866)) (.spT (.lf 204643415 204643415) (.lf 217696783 235111947))) (.spC (.lf 297743690 326593004) (.lf 297743690 326593004)))) (.spC (.spT (.spC (.spT (.lf 205821697 205821697) (.lf 218967582 236270680)) (.spT (.lf 206997246 206997246) (.lf 220365705 237668803))) (.lf 301835252 330514531)) (.spT (.spC (.spT (.lf 208169679 208169679) (.lf 221763828 238999782)) (.spT (.lf 209338713 209338713) (.lf 223070884 240306838))) (.lf 305689730 334447140))))) = true) :=
  ⟨c4_B0d_sub_74, c4_B0d_sub_75, c4_B0d_sub_76⟩
