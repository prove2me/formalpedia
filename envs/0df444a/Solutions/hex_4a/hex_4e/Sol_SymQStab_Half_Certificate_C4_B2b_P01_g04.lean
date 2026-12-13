-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P01_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:22:42.661872+00:00
-- url     : https://prove2.me/submissions/b9d156f8-55d8-4b6d-bc11-794f22d56f2a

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
import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

private theorem c4_B2b_sub_34_p0 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34959422 34959422) (.lf 36189284 43300861)) (.spT (.lf 34905349 34905349) (.lf 36153960 43230213))) (.spC (.spT (.lf 34852893 34852893) (.lf 36118671 43177262)) (.spT (.lf 34802001 34802001) (.lf 36083416 43124379)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_34_p1 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34752626 34752626) (.lf 36065857 43071634)) (.spT (.lf 34704722 34704722) (.lf 36030671 43018855))) (.spC (.spT (.lf 34658243 34658243) (.lf 35995485 42966041)) (.spT (.lf 34613146 34613146) (.lf 35977909 42913314)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_34_p2 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34569390 34569390) (.lf 35942585 42860413)) (.spT (.lf 34526936 34526936) (.lf 35925043 42825330))) (.spC (.spT (.lf 34485745 34485745) (.lf 35889995 42772757)) (.spT (.lf 34445781 34445781) (.lf 35872470 42737708)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_34_p3 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34407008 34407008) (.lf 35854954 42685178)) (.spT (.lf 34369392 34369392) (.lf 35837456 42650180))) (.spC (.spT (.lf 34332900 34332900) (.lf 35802475 42615200)) (.spT (.lf 34297501 34297501) (.lf 35784993 42562755)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_34_p4 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34263165 34263165) (.lf 35768072 42528340)) (.spT (.lf 34229861 34229861) (.lf 35750607 42493411))) (.spC (.spT (.lf 34197562 34197562) (.lf 35733160 42458498)) (.spT (.lf 34166240 34166240) (.lf 35715712 42423602)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_34_p5 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34135869 34135869) (.lf 35698281 42388715)) (.spT (.lf 34106424 34106424) (.lf 35680859 42353871))) (.spC (.spT (.lf 34077879 34077879) (.lf 35680850 42336440)) (.spT (.lf 34050212 34050212) (.lf 35663436 42301612)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_34_p6 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34023399 34023399) (.lf 35646091 42266878)) (.spT (.lf 33997419 33997419) (.lf 35646091 42249473))) (.spC (.spT (.lf 33972249 33972249) (.lf 35628694 42214687)) (.spT (.lf 33947869 33947869) (.lf 35611297 42197291)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_34_p7 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33924260 33924260) (.lf 35611297 42162514)) (.spT (.lf 33901401 33901401) (.lf 35593917 42145134))) (.spC (.spT (.lf 33879274 33879274) (.lf 35593917 42127754)) (.spT (.lf 33857861 33857861) (.lf 35576537 42092995)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_34 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 34959422 34959422) (.lf 36189284 43300861)) (.spT (.lf 34905349 34905349) (.lf 36153960 43230213))) (.spC (.spT (.lf 34852893 34852893) (.lf 36118671 43177262)) (.spT (.lf 34802001 34802001) (.lf 36083416 43124379)))) (.spC (.spC (.spT (.lf 34752626 34752626) (.lf 36065857 43071634)) (.spT (.lf 34704722 34704722) (.lf 36030671 43018855))) (.spC (.spT (.lf 34658243 34658243) (.lf 35995485 42966041)) (.spT (.lf 34613146 34613146) (.lf 35977909 42913314))))) (.spC (.spC (.spC (.spT (.lf 34569390 34569390) (.lf 35942585 42860413)) (.spT (.lf 34526936 34526936) (.lf 35925043 42825330))) (.spC (.spT (.lf 34485745 34485745) (.lf 35889995 42772757)) (.spT (.lf 34445781 34445781) (.lf 35872470 42737708)))) (.spC (.spC (.spT (.lf 34407008 34407008) (.lf 35854954 42685178)) (.spT (.lf 34369392 34369392) (.lf 35837456 42650180))) (.spC (.spT (.lf 34332900 34332900) (.lf 35802475 42615200)) (.spT (.lf 34297501 34297501) (.lf 35784993 42562755)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34263165 34263165) (.lf 35768072 42528340)) (.spT (.lf 34229861 34229861) (.lf 35750607 42493411))) (.spC (.spT (.lf 34197562 34197562) (.lf 35733160 42458498)) (.spT (.lf 34166240 34166240) (.lf 35715712 42423602)))) (.spC (.spC (.spT (.lf 34135869 34135869) (.lf 35698281 42388715)) (.spT (.lf 34106424 34106424) (.lf 35680859 42353871))) (.spC (.spT (.lf 34077879 34077879) (.lf 35680850 42336440)) (.spT (.lf 34050212 34050212) (.lf 35663436 42301612))))) (.spC (.spC (.spC (.spT (.lf 34023399 34023399) (.lf 35646091 42266878)) (.spT (.lf 33997419 33997419) (.lf 35646091 42249473))) (.spC (.spT (.lf 33972249 33972249) (.lf 35628694 42214687)) (.spT (.lf 33947869 33947869) (.lf 35611297 42197291)))) (.spC (.spC (.spT (.lf 33924260 33924260) (.lf 35611297 42162514)) (.spT (.lf 33901401 33901401) (.lf 35593917 42145134))) (.spC (.spT (.lf 33879274 33879274) (.lf 35593917 42127754)) (.spT (.lf 33857861 33857861) (.lf 35576537 42092995))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) c4_B2b_sub_34_p0 c4_B2b_sub_34_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) c4_B2b_sub_34_p2 c4_B2b_sub_34_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) c4_B2b_sub_34_p4 c4_B2b_sub_34_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) c4_B2b_sub_34_p6 c4_B2b_sub_34_p7)))

private theorem c4_B2b_sub_35_p0 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61321023 61321023) (.lf 63436633 77549874)) (.spT (.lf 61111188 61111188) (.lf 63343798 77333261))) (.spC (.spT (.lf 60920936 60920936) (.lf 63220110 77116709)) (.spT (.lf 60748506 60748506) (.lf 63158402 76931584)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_35_p1 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60592341 60592341) (.lf 63066380 76747540)) (.spT (.lf 60451050 60451050) (.lf 63004852 76593719))) (.spC (.spT (.lf 60323396 60323396) (.lf 62943368 76440049)) (.spT (.lf 60208267 60208267) (.lf 62912649 76317173)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_35_p2 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60104669 60104669) (.lf 62882050 76194355)) (.spT (.lf 60011702 60011702) (.lf 62851361 76102288))) (.spC (.spT (.lf 59928558 59928558) (.lf 62820687 75979606)) (.spT (.lf 59854505 59854505) (.lf 62820687 75918258)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_35_p3 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59788876 59788876) (.lf 62790013 75826220)) (.spT (.lf 59731070 59731070) (.lf 62820672 75764902))) (.spC (.spT (.lf 59680535 59680535) (.lf 62820687 75734213)) (.spT (.lf 59636770 59636770) (.lf 62820687 75672864)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_35_p4 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59599316 59599316) (.lf 62850554 75643161)) (.spT (.lf 59567753 59567753) (.lf 62881242 75612473))) (.spC (.spT (.lf 59541696 59541696) (.lf 62911961 75581784)) (.spT (.lf 59520790 59520790) (.lf 62942680 75551065)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_35_p5 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59504708 59504708) (.lf 62973429 75520301)) (.spT (.lf 59493152 59493152) (.lf 63004177 75520301))) (.spC (.spT (.lf 59485842 59485842) (.lf 63034926 75520301)) (.spT (.lf 59482522 59482522) (.lf 63096514 75520301)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_35_p6 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59482955 59482955) (.lf 63127293 75520211)) (.spT (.lf 59486920 59486920) (.lf 63188971 75520211))) (.spC (.spT (.lf 59494214 59494214) (.lf 63250709 75520181)) (.spT (.lf 59504646 59504646) (.lf 63281609 75551080)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_35_p7 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59518039 59518039) (.lf 63343377 75551095)) (.spT (.lf 59534229 59534229) (.lf 63405266 75582040))) (.spC (.spT (.lf 59553062 59553062) (.lf 63467216 75613015)) (.spT (.lf 59574396 59574396) (.lf 63529226 75644020)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_35 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 61321023 61321023) (.lf 63436633 77549874)) (.spT (.lf 61111188 61111188) (.lf 63343798 77333261))) (.spC (.spT (.lf 60920936 60920936) (.lf 63220110 77116709)) (.spT (.lf 60748506 60748506) (.lf 63158402 76931584)))) (.spC (.spC (.spT (.lf 60592341 60592341) (.lf 63066380 76747540)) (.spT (.lf 60451050 60451050) (.lf 63004852 76593719))) (.spC (.spT (.lf 60323396 60323396) (.lf 62943368 76440049)) (.spT (.lf 60208267 60208267) (.lf 62912649 76317173))))) (.spC (.spC (.spC (.spT (.lf 60104669 60104669) (.lf 62882050 76194355)) (.spT (.lf 60011702 60011702) (.lf 62851361 76102288))) (.spC (.spT (.lf 59928558 59928558) (.lf 62820687 75979606)) (.spT (.lf 59854505 59854505) (.lf 62820687 75918258)))) (.spC (.spC (.spT (.lf 59788876 59788876) (.lf 62790013 75826220)) (.spT (.lf 59731070 59731070) (.lf 62820672 75764902))) (.spC (.spT (.lf 59680535 59680535) (.lf 62820687 75734213)) (.spT (.lf 59636770 59636770) (.lf 62820687 75672864)))))) (.spC (.spC (.spC (.spC (.spT (.lf 59599316 59599316) (.lf 62850554 75643161)) (.spT (.lf 59567753 59567753) (.lf 62881242 75612473))) (.spC (.spT (.lf 59541696 59541696) (.lf 62911961 75581784)) (.spT (.lf 59520790 59520790) (.lf 62942680 75551065)))) (.spC (.spC (.spT (.lf 59504708 59504708) (.lf 62973429 75520301)) (.spT (.lf 59493152 59493152) (.lf 63004177 75520301))) (.spC (.spT (.lf 59485842 59485842) (.lf 63034926 75520301)) (.spT (.lf 59482522 59482522) (.lf 63096514 75520301))))) (.spC (.spC (.spC (.spT (.lf 59482955 59482955) (.lf 63127293 75520211)) (.spT (.lf 59486920 59486920) (.lf 63188971 75520211))) (.spC (.spT (.lf 59494214 59494214) (.lf 63250709 75520181)) (.spT (.lf 59504646 59504646) (.lf 63281609 75551080)))) (.spC (.spC (.spT (.lf 59518039 59518039) (.lf 63343377 75551095)) (.spT (.lf 59534229 59534229) (.lf 63405266 75582040))) (.spC (.spT (.lf 59553062 59553062) (.lf 63467216 75613015)) (.spT (.lf 59574396 59574396) (.lf 63529226 75644020))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) c4_B2b_sub_35_p0 c4_B2b_sub_35_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) c4_B2b_sub_35_p2 c4_B2b_sub_35_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) c4_B2b_sub_35_p4 c4_B2b_sub_35_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) c4_B2b_sub_35_p6 c4_B2b_sub_35_p7)))

private theorem c4_B2b_sub_36_p0 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 96867652 119253616) (.lf 113233420 140042564)) (.spT (.lf 96613849 118714446) (.lf 113454795 139987221))) (.spC (.spT (.lf 96849723 118717692) (.lf 113731785 140042402)) (.spT (.lf 97086520 118721168) (.lf 114009858 140098017)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_36_p1 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 97146663 118769442) (.lf 114342739 140208705)) (.spT (.lf 97431689 118874279) (.lf 114678218 140376445))) (.spC (.spT (.lf 97540590 118968715) (.lf 115070926 140544514)) (.spT (.lf 97826632 119130411) (.lf 115408377 140769481)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_36_p2 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 98209659 119323252) (.lf 115860243 141047047)) (.spT (.lf 98497946 119088991) (.lf 116200342 141330463))) (.spC (.spT (.lf 98882987 119285962) (.lf 116654584 141614378)) (.spT (.lf 99221627 119494853) (.lf 117054086 141899737)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_36_p3 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 99609375 119922269) (.lf 117511521 142185194)) (.spT (.lf 99768823 120180080) (.lf 117971449 142530140))) (.spC (.spT (.lf 99879035 120218440) (.lf 118375153 142876184)) (.spT (.lf 100269951 120477241) (.lf 118838461 143223665)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_36 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 96867652 119253616) (.lf 113233420 140042564)) (.spT (.lf 96613849 118714446) (.lf 113454795 139987221))) (.spC (.spT (.lf 96849723 118717692) (.lf 113731785 140042402)) (.spT (.lf 97086520 118721168) (.lf 114009858 140098017)))) (.spC (.spC (.spT (.lf 97146663 118769442) (.lf 114342739 140208705)) (.spT (.lf 97431689 118874279) (.lf 114678218 140376445))) (.spC (.spT (.lf 97540590 118968715) (.lf 115070926 140544514)) (.spT (.lf 97826632 119130411) (.lf 115408377 140769481))))) (.spC (.spC (.spC (.spT (.lf 98209659 119323252) (.lf 115860243 141047047)) (.spT (.lf 98497946 119088991) (.lf 116200342 141330463))) (.spC (.spT (.lf 98882987 119285962) (.lf 116654584 141614378)) (.spT (.lf 99221627 119494853) (.lf 117054086 141899737)))) (.spC (.spC (.spT (.lf 99609375 119922269) (.lf 117511521 142185194)) (.spT (.lf 99768823 120180080) (.lf 117971449 142530140))) (.spC (.spT (.lf 99879035 120218440) (.lf 118375153 142876184)) (.spT (.lf 100269951 120477241) (.lf 118838461 143223665)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B2b_sub_36_p0 c4_B2b_sub_36_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) c4_B2b_sub_36_p2 c4_B2b_sub_36_p3))

private theorem c4_B2b_sub_37_p0 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 179447705 224981609) (.lf 179447705 224981609)) (.lf 211698675 267982902)) (.spT (.spC (.lf 180880852 226201722) (.lf 180880852 226201722)) (.lf 213882208 269646546))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_37_p1 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 182565479 227477151) (.lf 182565479 227477151)) (.lf 215874192 271326596)) (.spT (.lf 184290928 228656719) (.lf 218418878 273023054))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_37_p2 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 185920295 229765458) (.lf 220349979 274954418)) (.spT (.lf 187929257 231443820) (.lf 222730971 276686049))) (.spC (.spT (.lf 189327646 232524943) (.lf 224908944 278648848)) (.spT (.lf 191094457 234305346) (.lf 227007800 280416305)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_37 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 179447705 224981609) (.lf 179447705 224981609)) (.lf 211698675 267982902)) (.spT (.spC (.lf 180880852 226201722) (.lf 180880852 226201722)) (.lf 213882208 269646546))) (.spC (.spT (.spC (.lf 182565479 227477151) (.lf 182565479 227477151)) (.lf 215874192 271326596)) (.spT (.lf 184290928 228656719) (.lf 218418878 273023054)))) (.spC (.spC (.spT (.lf 185920295 229765458) (.lf 220349979 274954418)) (.spT (.lf 187929257 231443820) (.lf 222730971 276686049))) (.spC (.spT (.lf 189327646 232524943) (.lf 224908944 278648848)) (.spT (.lf 191094457 234305346) (.lf 227007800 280416305))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B2b_sub_37_p0 c4_B2b_sub_37_p1) c4_B2b_sub_37_p2)

private theorem c4_B2b_sub_38_p0 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 341950546 446430461) (.lf 341950546 446430461)) (.lf 404338752 537248736)) (.spT (.spC (.lf 349943180 453309662) (.lf 349943180 453309662)) (.lf 414747472 545655779))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_38_p1 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 358244534 460137783) (.lf 358244534 460137783)) (.lf 424586115 554674535)) (.spT (.spC (.lf 366032459 466901412) (.lf 366032459 466901412)) (.lf 433816248 562646013))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_38 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 341950546 446430461) (.lf 341950546 446430461)) (.lf 404338752 537248736)) (.spT (.spC (.lf 349943180 453309662) (.lf 349943180 453309662)) (.lf 414747472 545655779))) (.spC (.spT (.spC (.lf 358244534 460137783) (.lf 358244534 460137783)) (.lf 424586115 554674535)) (.spT (.spC (.lf 366032459 466901412) (.lf 366032459 466901412)) (.lf 433816248 562646013)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B2b_sub_38_p0 c4_B2b_sub_38_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 34959422 34959422) (.lf 36189284 43300861)) (.spT (.lf 34905349 34905349) (.lf 36153960 43230213))) (.spC (.spT (.lf 34852893 34852893) (.lf 36118671 43177262)) (.spT (.lf 34802001 34802001) (.lf 36083416 43124379)))) (.spC (.spC (.spT (.lf 34752626 34752626) (.lf 36065857 43071634)) (.spT (.lf 34704722 34704722) (.lf 36030671 43018855))) (.spC (.spT (.lf 34658243 34658243) (.lf 35995485 42966041)) (.spT (.lf 34613146 34613146) (.lf 35977909 42913314))))) (.spC (.spC (.spC (.spT (.lf 34569390 34569390) (.lf 35942585 42860413)) (.spT (.lf 34526936 34526936) (.lf 35925043 42825330))) (.spC (.spT (.lf 34485745 34485745) (.lf 35889995 42772757)) (.spT (.lf 34445781 34445781) (.lf 35872470 42737708)))) (.spC (.spC (.spT (.lf 34407008 34407008) (.lf 35854954 42685178)) (.spT (.lf 34369392 34369392) (.lf 35837456 42650180))) (.spC (.spT (.lf 34332900 34332900) (.lf 35802475 42615200)) (.spT (.lf 34297501 34297501) (.lf 35784993 42562755)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34263165 34263165) (.lf 35768072 42528340)) (.spT (.lf 34229861 34229861) (.lf 35750607 42493411))) (.spC (.spT (.lf 34197562 34197562) (.lf 35733160 42458498)) (.spT (.lf 34166240 34166240) (.lf 35715712 42423602)))) (.spC (.spC (.spT (.lf 34135869 34135869) (.lf 35698281 42388715)) (.spT (.lf 34106424 34106424) (.lf 35680859 42353871))) (.spC (.spT (.lf 34077879 34077879) (.lf 35680850 42336440)) (.spT (.lf 34050212 34050212) (.lf 35663436 42301612))))) (.spC (.spC (.spC (.spT (.lf 34023399 34023399) (.lf 35646091 42266878)) (.spT (.lf 33997419 33997419) (.lf 35646091 42249473))) (.spC (.spT (.lf 33972249 33972249) (.lf 35628694 42214687)) (.spT (.lf 33947869 33947869) (.lf 35611297 42197291)))) (.spC (.spC (.spT (.lf 33924260 33924260) (.lf 35611297 42162514)) (.spT (.lf 33901401 33901401) (.lf 35593917 42145134))) (.spC (.spT (.lf 33879274 33879274) (.lf 35593917 42127754)) (.spT (.lf 33857861 33857861) (.lf 35576537 42092995))))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 61321023 61321023) (.lf 63436633 77549874)) (.spT (.lf 61111188 61111188) (.lf 63343798 77333261))) (.spC (.spT (.lf 60920936 60920936) (.lf 63220110 77116709)) (.spT (.lf 60748506 60748506) (.lf 63158402 76931584)))) (.spC (.spC (.spT (.lf 60592341 60592341) (.lf 63066380 76747540)) (.spT (.lf 60451050 60451050) (.lf 63004852 76593719))) (.spC (.spT (.lf 60323396 60323396) (.lf 62943368 76440049)) (.spT (.lf 60208267 60208267) (.lf 62912649 76317173))))) (.spC (.spC (.spC (.spT (.lf 60104669 60104669) (.lf 62882050 76194355)) (.spT (.lf 60011702 60011702) (.lf 62851361 76102288))) (.spC (.spT (.lf 59928558 59928558) (.lf 62820687 75979606)) (.spT (.lf 59854505 59854505) (.lf 62820687 75918258)))) (.spC (.spC (.spT (.lf 59788876 59788876) (.lf 62790013 75826220)) (.spT (.lf 59731070 59731070) (.lf 62820672 75764902))) (.spC (.spT (.lf 59680535 59680535) (.lf 62820687 75734213)) (.spT (.lf 59636770 59636770) (.lf 62820687 75672864)))))) (.spC (.spC (.spC (.spC (.spT (.lf 59599316 59599316) (.lf 62850554 75643161)) (.spT (.lf 59567753 59567753) (.lf 62881242 75612473))) (.spC (.spT (.lf 59541696 59541696) (.lf 62911961 75581784)) (.spT (.lf 59520790 59520790) (.lf 62942680 75551065)))) (.spC (.spC (.spT (.lf 59504708 59504708) (.lf 62973429 75520301)) (.spT (.lf 59493152 59493152) (.lf 63004177 75520301))) (.spC (.spT (.lf 59485842 59485842) (.lf 63034926 75520301)) (.spT (.lf 59482522 59482522) (.lf 63096514 75520301))))) (.spC (.spC (.spC (.spT (.lf 59482955 59482955) (.lf 63127293 75520211)) (.spT (.lf 59486920 59486920) (.lf 63188971 75520211))) (.spC (.spT (.lf 59494214 59494214) (.lf 63250709 75520181)) (.spT (.lf 59504646 59504646) (.lf 63281609 75551080)))) (.spC (.spC (.spT (.lf 59518039 59518039) (.lf 63343377 75551095)) (.spT (.lf 59534229 59534229) (.lf 63405266 75582040))) (.spC (.spT (.lf 59553062 59553062) (.lf 63467216 75613015)) (.spT (.lf 59574396 59574396) (.lf 63529226 75644020))))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 96867652 119253616) (.lf 113233420 140042564)) (.spT (.lf 96613849 118714446) (.lf 113454795 139987221))) (.spC (.spT (.lf 96849723 118717692) (.lf 113731785 140042402)) (.spT (.lf 97086520 118721168) (.lf 114009858 140098017)))) (.spC (.spC (.spT (.lf 97146663 118769442) (.lf 114342739 140208705)) (.spT (.lf 97431689 118874279) (.lf 114678218 140376445))) (.spC (.spT (.lf 97540590 118968715) (.lf 115070926 140544514)) (.spT (.lf 97826632 119130411) (.lf 115408377 140769481))))) (.spC (.spC (.spC (.spT (.lf 98209659 119323252) (.lf 115860243 141047047)) (.spT (.lf 98497946 119088991) (.lf 116200342 141330463))) (.spC (.spT (.lf 98882987 119285962) (.lf 116654584 141614378)) (.spT (.lf 99221627 119494853) (.lf 117054086 141899737)))) (.spC (.spC (.spT (.lf 99609375 119922269) (.lf 117511521 142185194)) (.spT (.lf 99768823 120180080) (.lf 117971449 142530140))) (.spC (.spT (.lf 99879035 120218440) (.lf 118375153 142876184)) (.spT (.lf 100269951 120477241) (.lf 118838461 143223665)))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 179447705 224981609) (.lf 179447705 224981609)) (.lf 211698675 267982902)) (.spT (.spC (.lf 180880852 226201722) (.lf 180880852 226201722)) (.lf 213882208 269646546))) (.spC (.spT (.spC (.lf 182565479 227477151) (.lf 182565479 227477151)) (.lf 215874192 271326596)) (.spT (.lf 184290928 228656719) (.lf 218418878 273023054)))) (.spC (.spC (.spT (.lf 185920295 229765458) (.lf 220349979 274954418)) (.spT (.lf 187929257 231443820) (.lf 222730971 276686049))) (.spC (.spT (.lf 189327646 232524943) (.lf 224908944 278648848)) (.spT (.lf 191094457 234305346) (.lf 227007800 280416305))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 341950546 446430461) (.lf 341950546 446430461)) (.lf 404338752 537248736)) (.spT (.spC (.lf 349943180 453309662) (.lf 349943180 453309662)) (.lf 414747472 545655779))) (.spC (.spT (.spC (.lf 358244534 460137783) (.lf 358244534 460137783)) (.lf 424586115 554674535)) (.spT (.spC (.lf 366032459 466901412) (.lf 366032459 466901412)) (.lf 433816248 562646013)))) = true) :=
  ⟨c4_B2b_sub_34, c4_B2b_sub_35, c4_B2b_sub_36, c4_B2b_sub_37, c4_B2b_sub_38⟩
