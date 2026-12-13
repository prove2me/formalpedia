-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P02_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:41:40.225286+00:00
-- url     : https://prove2.me/submissions/135751af-6822-44ab-8367-a8a8dc570ea3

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

private theorem c4_B1a_sub_44_p0 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33685842 33685842) (.lf 37028075 39805924)) (.spT (.lf 33633739 33633739) (.lf 36991933 39751711))) (.spC (.spT (.lf 33583193 33583193) (.lf 36955826 39715603)) (.spT (.lf 33534155 33534155) (.lf 36919754 39661495)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_44_p1 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33486579 33486579) (.lf 36883717 39625511)) (.spT (.lf 33440420 33440420) (.lf 36847715 39571508))) (.spC (.spT (.lf 33395634 33395634) (.lf 36811748 39535542)) (.spT (.lf 33352180 33352180) (.lf 36775817 39481645)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_44_p2 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33310019 33310019) (.lf 36740077 39445931)) (.spT (.lf 33269111 33269111) (.lf 36722138 39410052))) (.spC (.spT (.lf 33229421 33229421) (.lf 36686294 39374208)) (.spT (.lf 33190913 33190913) (.lf 36668389 39338399)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_44_p3 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33153552 33153552) (.lf 36632607 39302599)) (.spT (.lf 33117306 33117306) (.lf 36614728 39266842))) (.spC (.spT (.lf 33082144 33082144) (.lf 36578989 39231112)) (.spT (.lf 33048035 33048035) (.lf 36561128 39213251)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_44_p4 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33014949 33014949) (.lf 36543735 39178066)) (.spT (.lf 32982858 32982858) (.lf 36508065 39142396))) (.spC (.spT (.lf 32951736 32951736) (.lf 36490248 39124570)) (.spT (.lf 32921555 32921555) (.lf 36472430 39088935)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_44_p5 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32892291 32892291) (.lf 36454630 39071143)) (.spT (.lf 32863918 32863918) (.lf 36436830 39035543))) (.spC (.spT (.lf 32836413 32836413) (.lf 36419030 39017743)) (.spT (.lf 32809754 32809754) (.lf 36401256 38999969)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_44_p6 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32783918 32783918) (.lf 36383499 38964403)) (.spT (.lf 32758884 32758884) (.lf 36365734 38946638))) (.spC (.spT (.lf 32734631 32734631) (.lf 36365734 38928881)) (.spT (.lf 32711140 32711140) (.lf 36347986 38911133)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_44_p7 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32688391 32688391) (.lf 36330255 38893420)) (.spT (.lf 32666364 32666364) (.lf 36312516 38875680))) (.spC (.spT (.lf 32645044 32645044) (.lf 36312516 38857941)) (.spT (.lf 32624411 32624411) (.lf 36294794 38840219)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_44 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 33685842 33685842) (.lf 37028075 39805924)) (.spT (.lf 33633739 33633739) (.lf 36991933 39751711))) (.spC (.spT (.lf 33583193 33583193) (.lf 36955826 39715603)) (.spT (.lf 33534155 33534155) (.lf 36919754 39661495)))) (.spC (.spC (.spT (.lf 33486579 33486579) (.lf 36883717 39625511)) (.spT (.lf 33440420 33440420) (.lf 36847715 39571508))) (.spC (.spT (.lf 33395634 33395634) (.lf 36811748 39535542)) (.spT (.lf 33352180 33352180) (.lf 36775817 39481645))))) (.spC (.spC (.spC (.spT (.lf 33310019 33310019) (.lf 36740077 39445931)) (.spT (.lf 33269111 33269111) (.lf 36722138 39410052))) (.spC (.spT (.lf 33229421 33229421) (.lf 36686294 39374208)) (.spT (.lf 33190913 33190913) (.lf 36668389 39338399)))) (.spC (.spC (.spT (.lf 33153552 33153552) (.lf 36632607 39302599)) (.spT (.lf 33117306 33117306) (.lf 36614728 39266842))) (.spC (.spT (.lf 33082144 33082144) (.lf 36578989 39231112)) (.spT (.lf 33048035 33048035) (.lf 36561128 39213251)))))) (.spC (.spC (.spC (.spC (.spT (.lf 33014949 33014949) (.lf 36543735 39178066)) (.spT (.lf 32982858 32982858) (.lf 36508065 39142396))) (.spC (.spT (.lf 32951736 32951736) (.lf 36490248 39124570)) (.spT (.lf 32921555 32921555) (.lf 36472430 39088935)))) (.spC (.spC (.spT (.lf 32892291 32892291) (.lf 36454630 39071143)) (.spT (.lf 32863918 32863918) (.lf 36436830 39035543))) (.spC (.spT (.lf 32836413 32836413) (.lf 36419030 39017743)) (.spT (.lf 32809754 32809754) (.lf 36401256 38999969))))) (.spC (.spC (.spC (.spT (.lf 32783918 32783918) (.lf 36383499 38964403)) (.spT (.lf 32758884 32758884) (.lf 36365734 38946638))) (.spC (.spT (.lf 32734631 32734631) (.lf 36365734 38928881)) (.spT (.lf 32711140 32711140) (.lf 36347986 38911133)))) (.spC (.spC (.spT (.lf 32688391 32688391) (.lf 36330255 38893420)) (.spT (.lf 32666364 32666364) (.lf 36312516 38875680))) (.spC (.spT (.lf 32645044 32645044) (.lf 36312516 38857941)) (.spT (.lf 32624411 32624411) (.lf 36294794 38840219))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) c4_B1a_sub_44_p0 c4_B1a_sub_44_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) c4_B1a_sub_44_p2 c4_B1a_sub_44_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) c4_B1a_sub_44_p4 c4_B1a_sub_44_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) c4_B1a_sub_44_p6 c4_B1a_sub_44_p7)))

private theorem c4_B1a_sub_45_p0 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59087083 59087083) (.lf 65206238 71003979)) (.spT (.lf 58884892 58884892) (.lf 65079068 70813224))) (.spC (.spT (.lf 58701571 58701571) (.lf 64920431 70622872)) (.spT (.lf 58535423 58535423) (.lf 64825380 70464453)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_45_p1 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58384947 58384947) (.lf 64730528 70306464)) (.spT (.lf 58248803 58248803) (.lf 64635800 70211737))) (.spC (.spT (.lf 58125799 58125799) (.lf 64572710 70117071)) (.spT (.lf 58014865 58014865) (.lf 64509681 69991014)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_45_p2 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57915040 57915040) (.lf 64448078 69898462)) (.spT (.lf 57825461 57825461) (.lf 64416625 69835555))) (.spC (.spT (.lf 57745346 57745346) (.lf 64385171 69772679)) (.spT (.lf 57673990 57673990) (.lf 64353749 69709833)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_45_p3 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57610753 57610753) (.lf 64322341 69678411)) (.spT (.lf 57555052 57555052) (.lf 64290934 69615596))) (.spC (.spT (.lf 57506358 57506358) (.lf 64290934 69584189)) (.spT (.lf 57464188 57464188) (.lf 64290934 69552796)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_45_p4 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57428098 57428098) (.lf 64322081 69553271)) (.spT (.lf 57397685 57397685) (.lf 64322081 69521879))) (.spC (.spT (.lf 57372577 57372577) (.lf 76499978 76499978)) (.spT (.lf 57352432 57352432) (.lf 76535384 76535384)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_45_p5 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57336937 57336937) (.lf 76574958 76574958)) (.spT (.lf 55079279 59461737) (.lf 76618425 76618425))) (.spC (.spT (.lf 55106173 59456809) (.lf 76665530 76665530)) (.spT (.lf 55133094 59483361) (.lf 76716038 76716038)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_45_p6 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55160014 59478398) (.lf 76769732 76769732)) (.spT (.lf 55186961 59504976) (.lf 76826411 76826411))) (.spC (.spT (.lf 55240881 59526642) (.lf 76885889 76885889)) (.spT (.lf 55267854 59300881) (.lf 76947994 76947994)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_45_p7 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55321761 59322319) (.lf 77012565 77012565)) (.spT (.lf 55348773 59348838) (.lf 77079454 77079454))) (.spC (.spT (.lf 55402878 59370347) (.lf 77148523 77148523)) (.spT (.lf 55176825 59396905) (.lf 77219641 77219641)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_45 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 59087083 59087083) (.lf 65206238 71003979)) (.spT (.lf 58884892 58884892) (.lf 65079068 70813224))) (.spC (.spT (.lf 58701571 58701571) (.lf 64920431 70622872)) (.spT (.lf 58535423 58535423) (.lf 64825380 70464453)))) (.spC (.spC (.spT (.lf 58384947 58384947) (.lf 64730528 70306464)) (.spT (.lf 58248803 58248803) (.lf 64635800 70211737))) (.spC (.spT (.lf 58125799 58125799) (.lf 64572710 70117071)) (.spT (.lf 58014865 58014865) (.lf 64509681 69991014))))) (.spC (.spC (.spC (.spT (.lf 57915040 57915040) (.lf 64448078 69898462)) (.spT (.lf 57825461 57825461) (.lf 64416625 69835555))) (.spC (.spT (.lf 57745346 57745346) (.lf 64385171 69772679)) (.spT (.lf 57673990 57673990) (.lf 64353749 69709833)))) (.spC (.spC (.spT (.lf 57610753 57610753) (.lf 64322341 69678411)) (.spT (.lf 57555052 57555052) (.lf 64290934 69615596))) (.spC (.spT (.lf 57506358 57506358) (.lf 64290934 69584189)) (.spT (.lf 57464188 57464188) (.lf 64290934 69552796)))))) (.spC (.spC (.spC (.spC (.spT (.lf 57428098 57428098) (.lf 64322081 69553271)) (.spT (.lf 57397685 57397685) (.lf 64322081 69521879))) (.spC (.spT (.lf 57372577 57372577) (.lf 76499978 76499978)) (.spT (.lf 57352432 57352432) (.lf 76535384 76535384)))) (.spC (.spC (.spT (.lf 57336937 57336937) (.lf 76574958 76574958)) (.spT (.lf 55079279 59461737) (.lf 76618425 76618425))) (.spC (.spT (.lf 55106173 59456809) (.lf 76665530 76665530)) (.spT (.lf 55133094 59483361) (.lf 76716038 76716038))))) (.spC (.spC (.spC (.spT (.lf 55160014 59478398) (.lf 76769732 76769732)) (.spT (.lf 55186961 59504976) (.lf 76826411 76826411))) (.spC (.spT (.lf 55240881 59526642) (.lf 76885889 76885889)) (.spT (.lf 55267854 59300881) (.lf 76947994 76947994)))) (.spC (.spC (.spT (.lf 55321761 59322319) (.lf 77012565 77012565)) (.spT (.lf 55348773 59348838) (.lf 77079454 77079454))) (.spC (.spT (.lf 55402878 59370347) (.lf 77148523 77148523)) (.spT (.lf 55176825 59396905) (.lf 77219641 77219641))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) c4_B1a_sub_45_p0 c4_B1a_sub_45_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) c4_B1a_sub_45_p2 c4_B1a_sub_45_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) c4_B1a_sub_45_p4 c4_B1a_sub_45_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) c4_B1a_sub_45_p6 c4_B1a_sub_45_p7)))

private theorem c4_B1a_sub_46_p0 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 99051171 109116513) (.lf 99051171 109116513)) (.lf 140253738 140253738)) (.spT (.spC (.lf 99196337 108690339) (.lf 99196337 108690339)) (.lf 140484266 140484266))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_46_p1 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 99341668 109231154) (.lf 99341668 109231154)) (.lf 140766155 140766155)) (.spT (.spC (.lf 99535884 109307772) (.lf 99535884 109307772)) (.lf 141089555 141089555))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_46_p2 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 99778898 109432066) (.lf 99778898 109432066)) (.lf 141446717 141446717)) (.spT (.spC (.lf 100022856 108696610) (.lf 100022856 108696610)) (.lf 141831476 141831476))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_46_p3 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 100316394 108866971) (.lf 100316394 108866971)) (.lf 142238885 142238885)) (.spT (.spC (.lf 100561667 109105493) (.lf 100561667 109105493)) (.lf 142664936 142664936))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_46_p4 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 99974333 109319421) (.lf 99974333 109319421)) (.lf 143106360 143106360)) (.spT (.spC (.lf 100732002 109607453) (.lf 100732002 109607453)) (.lf 143560472 143560472))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_46_p5 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 95812979 95812979) (.lf 100905799 109926312)) (.lf 100611040 109828059)) (.lf 144025052 144025052)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_46_p6 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 96012303 96012303) (.lf 101224893 110167283)) (.spT (.lf 96116517 96116517) (.lf 101373390 110266280))) (.lf 144498254 144498254)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_46_p7 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 96223488 96223488) (.lf 101522361 110399336)) (.spT (.lf 96333025 96333025) (.lf 101621698 110498673))) (.lf 144978538 144978538)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_46_p8 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 96444953 96444953) (.lf 101820372 110641235)) (.spT (.lf 96559111 96559111) (.lf 101920000 110790678))) (.lf 145464613 145464613)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_46_p9 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 96675349 96675349) (.lf 102096065 110913387)) (.spT (.lf 96793526 96793526) (.lf 102245401 111062723))) (.lf 145955389 145955389)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_46_p10 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 96913516 96913516) (.lf 102418265 111156425)) (.spT (.lf 97035196 97035196) (.lf 102568732 111306893))) (.lf 146449947 146449947)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_46 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 99051171 109116513) (.lf 99051171 109116513)) (.lf 140253738 140253738)) (.spT (.spC (.lf 99196337 108690339) (.lf 99196337 108690339)) (.lf 140484266 140484266))) (.spC (.spT (.spC (.lf 99341668 109231154) (.lf 99341668 109231154)) (.lf 140766155 140766155)) (.spT (.spC (.lf 99535884 109307772) (.lf 99535884 109307772)) (.lf 141089555 141089555)))) (.spC (.spC (.spT (.spC (.lf 99778898 109432066) (.lf 99778898 109432066)) (.lf 141446717 141446717)) (.spT (.spC (.lf 100022856 108696610) (.lf 100022856 108696610)) (.lf 141831476 141831476))) (.spC (.spT (.spC (.lf 100316394 108866971) (.lf 100316394 108866971)) (.lf 142238885 142238885)) (.spT (.spC (.lf 100561667 109105493) (.lf 100561667 109105493)) (.lf 142664936 142664936))))) (.spC (.spC (.spC (.spT (.spC (.lf 99974333 109319421) (.lf 99974333 109319421)) (.lf 143106360 143106360)) (.spT (.spC (.lf 100732002 109607453) (.lf 100732002 109607453)) (.lf 143560472 143560472))) (.spC (.spT (.spC (.spT (.lf 95812979 95812979) (.lf 100905799 109926312)) (.lf 100611040 109828059)) (.lf 144025052 144025052)) (.spT (.spC (.spT (.lf 96012303 96012303) (.lf 101224893 110167283)) (.spT (.lf 96116517 96116517) (.lf 101373390 110266280))) (.lf 144498254 144498254)))) (.spC (.spC (.spT (.spC (.spT (.lf 96223488 96223488) (.lf 101522361 110399336)) (.spT (.lf 96333025 96333025) (.lf 101621698 110498673))) (.lf 144978538 144978538)) (.spT (.spC (.spT (.lf 96444953 96444953) (.lf 101820372 110641235)) (.spT (.lf 96559111 96559111) (.lf 101920000 110790678))) (.lf 145464613 145464613))) (.spC (.spT (.spC (.spT (.lf 96675349 96675349) (.lf 102096065 110913387)) (.spT (.lf 96793526 96793526) (.lf 102245401 111062723))) (.lf 145955389 145955389)) (.spT (.spC (.spT (.lf 96913516 96913516) (.lf 102418265 111156425)) (.spT (.lf 97035196 97035196) (.lf 102568732 111306893))) (.lf 146449947 146449947)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) c4_B1a_sub_46_p0 c4_B1a_sub_46_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) c4_B1a_sub_46_p2 c4_B1a_sub_46_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) c4_B1a_sub_46_p4 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) c4_B1a_sub_46_p5 c4_B1a_sub_46_p6)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) c4_B1a_sub_46_p7 c4_B1a_sub_46_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) c4_B1a_sub_46_p9 c4_B1a_sub_46_p10))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 33685842 33685842) (.lf 37028075 39805924)) (.spT (.lf 33633739 33633739) (.lf 36991933 39751711))) (.spC (.spT (.lf 33583193 33583193) (.lf 36955826 39715603)) (.spT (.lf 33534155 33534155) (.lf 36919754 39661495)))) (.spC (.spC (.spT (.lf 33486579 33486579) (.lf 36883717 39625511)) (.spT (.lf 33440420 33440420) (.lf 36847715 39571508))) (.spC (.spT (.lf 33395634 33395634) (.lf 36811748 39535542)) (.spT (.lf 33352180 33352180) (.lf 36775817 39481645))))) (.spC (.spC (.spC (.spT (.lf 33310019 33310019) (.lf 36740077 39445931)) (.spT (.lf 33269111 33269111) (.lf 36722138 39410052))) (.spC (.spT (.lf 33229421 33229421) (.lf 36686294 39374208)) (.spT (.lf 33190913 33190913) (.lf 36668389 39338399)))) (.spC (.spC (.spT (.lf 33153552 33153552) (.lf 36632607 39302599)) (.spT (.lf 33117306 33117306) (.lf 36614728 39266842))) (.spC (.spT (.lf 33082144 33082144) (.lf 36578989 39231112)) (.spT (.lf 33048035 33048035) (.lf 36561128 39213251)))))) (.spC (.spC (.spC (.spC (.spT (.lf 33014949 33014949) (.lf 36543735 39178066)) (.spT (.lf 32982858 32982858) (.lf 36508065 39142396))) (.spC (.spT (.lf 32951736 32951736) (.lf 36490248 39124570)) (.spT (.lf 32921555 32921555) (.lf 36472430 39088935)))) (.spC (.spC (.spT (.lf 32892291 32892291) (.lf 36454630 39071143)) (.spT (.lf 32863918 32863918) (.lf 36436830 39035543))) (.spC (.spT (.lf 32836413 32836413) (.lf 36419030 39017743)) (.spT (.lf 32809754 32809754) (.lf 36401256 38999969))))) (.spC (.spC (.spC (.spT (.lf 32783918 32783918) (.lf 36383499 38964403)) (.spT (.lf 32758884 32758884) (.lf 36365734 38946638))) (.spC (.spT (.lf 32734631 32734631) (.lf 36365734 38928881)) (.spT (.lf 32711140 32711140) (.lf 36347986 38911133)))) (.spC (.spC (.spT (.lf 32688391 32688391) (.lf 36330255 38893420)) (.spT (.lf 32666364 32666364) (.lf 36312516 38875680))) (.spC (.spT (.lf 32645044 32645044) (.lf 36312516 38857941)) (.spT (.lf 32624411 32624411) (.lf 36294794 38840219))))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 59087083 59087083) (.lf 65206238 71003979)) (.spT (.lf 58884892 58884892) (.lf 65079068 70813224))) (.spC (.spT (.lf 58701571 58701571) (.lf 64920431 70622872)) (.spT (.lf 58535423 58535423) (.lf 64825380 70464453)))) (.spC (.spC (.spT (.lf 58384947 58384947) (.lf 64730528 70306464)) (.spT (.lf 58248803 58248803) (.lf 64635800 70211737))) (.spC (.spT (.lf 58125799 58125799) (.lf 64572710 70117071)) (.spT (.lf 58014865 58014865) (.lf 64509681 69991014))))) (.spC (.spC (.spC (.spT (.lf 57915040 57915040) (.lf 64448078 69898462)) (.spT (.lf 57825461 57825461) (.lf 64416625 69835555))) (.spC (.spT (.lf 57745346 57745346) (.lf 64385171 69772679)) (.spT (.lf 57673990 57673990) (.lf 64353749 69709833)))) (.spC (.spC (.spT (.lf 57610753 57610753) (.lf 64322341 69678411)) (.spT (.lf 57555052 57555052) (.lf 64290934 69615596))) (.spC (.spT (.lf 57506358 57506358) (.lf 64290934 69584189)) (.spT (.lf 57464188 57464188) (.lf 64290934 69552796)))))) (.spC (.spC (.spC (.spC (.spT (.lf 57428098 57428098) (.lf 64322081 69553271)) (.spT (.lf 57397685 57397685) (.lf 64322081 69521879))) (.spC (.spT (.lf 57372577 57372577) (.lf 76499978 76499978)) (.spT (.lf 57352432 57352432) (.lf 76535384 76535384)))) (.spC (.spC (.spT (.lf 57336937 57336937) (.lf 76574958 76574958)) (.spT (.lf 55079279 59461737) (.lf 76618425 76618425))) (.spC (.spT (.lf 55106173 59456809) (.lf 76665530 76665530)) (.spT (.lf 55133094 59483361) (.lf 76716038 76716038))))) (.spC (.spC (.spC (.spT (.lf 55160014 59478398) (.lf 76769732 76769732)) (.spT (.lf 55186961 59504976) (.lf 76826411 76826411))) (.spC (.spT (.lf 55240881 59526642) (.lf 76885889 76885889)) (.spT (.lf 55267854 59300881) (.lf 76947994 76947994)))) (.spC (.spC (.spT (.lf 55321761 59322319) (.lf 77012565 77012565)) (.spT (.lf 55348773 59348838) (.lf 77079454 77079454))) (.spC (.spT (.lf 55402878 59370347) (.lf 77148523 77148523)) (.spT (.lf 55176825 59396905) (.lf 77219641 77219641))))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 99051171 109116513) (.lf 99051171 109116513)) (.lf 140253738 140253738)) (.spT (.spC (.lf 99196337 108690339) (.lf 99196337 108690339)) (.lf 140484266 140484266))) (.spC (.spT (.spC (.lf 99341668 109231154) (.lf 99341668 109231154)) (.lf 140766155 140766155)) (.spT (.spC (.lf 99535884 109307772) (.lf 99535884 109307772)) (.lf 141089555 141089555)))) (.spC (.spC (.spT (.spC (.lf 99778898 109432066) (.lf 99778898 109432066)) (.lf 141446717 141446717)) (.spT (.spC (.lf 100022856 108696610) (.lf 100022856 108696610)) (.lf 141831476 141831476))) (.spC (.spT (.spC (.lf 100316394 108866971) (.lf 100316394 108866971)) (.lf 142238885 142238885)) (.spT (.spC (.lf 100561667 109105493) (.lf 100561667 109105493)) (.lf 142664936 142664936))))) (.spC (.spC (.spC (.spT (.spC (.lf 99974333 109319421) (.lf 99974333 109319421)) (.lf 143106360 143106360)) (.spT (.spC (.lf 100732002 109607453) (.lf 100732002 109607453)) (.lf 143560472 143560472))) (.spC (.spT (.spC (.spT (.lf 95812979 95812979) (.lf 100905799 109926312)) (.lf 100611040 109828059)) (.lf 144025052 144025052)) (.spT (.spC (.spT (.lf 96012303 96012303) (.lf 101224893 110167283)) (.spT (.lf 96116517 96116517) (.lf 101373390 110266280))) (.lf 144498254 144498254)))) (.spC (.spC (.spT (.spC (.spT (.lf 96223488 96223488) (.lf 101522361 110399336)) (.spT (.lf 96333025 96333025) (.lf 101621698 110498673))) (.lf 144978538 144978538)) (.spT (.spC (.spT (.lf 96444953 96444953) (.lf 101820372 110641235)) (.spT (.lf 96559111 96559111) (.lf 101920000 110790678))) (.lf 145464613 145464613))) (.spC (.spT (.spC (.spT (.lf 96675349 96675349) (.lf 102096065 110913387)) (.spT (.lf 96793526 96793526) (.lf 102245401 111062723))) (.lf 145955389 145955389)) (.spT (.spC (.spT (.lf 96913516 96913516) (.lf 102418265 111156425)) (.spT (.lf 97035196 97035196) (.lf 102568732 111306893))) (.lf 146449947 146449947)))))) = true) :=
  ⟨c4_B1a_sub_44, c4_B1a_sub_45, c4_B1a_sub_46⟩
