-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P03_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:35:11.484814+00:00
-- url     : https://prove2.me/submissions/ac0a5d4a-75b6-4c4c-804d-6a778347361e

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_68_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 17399043 17399043) (.lf 19139981 21231200)) (.spT (.lf 17351509 17351509) (.lf 19102671 21193890))) (.lf 29997913 33326359)) (.spT (.spT (.lf 16336395 18133576) (.lf 19009624 21140958)) (.lf 29804033 33177202))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_68_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16235663 18038160) (.lf 18935443 21033807)) (.spT (.lf 16119816 17905316) (.lf 18843255 20923181))) (.spC (.lf 29695884 33064497) (.lf 29695884 33064497))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_68_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16049438 17836055) (.lf 18760987 20840744)) (.spT (.lf 15971224 17759270) (.lf 18669559 20749317))) (.spC (.lf 29450965 32743451) (.lf 29450965 32743451))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_68_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15890763 17685720) (.lf 18575503 20660703)) (.spT (.lf 15813623 17591955) (.lf 18485331 20552496))) (.spC (.lf 29193251 32527020) (.lf 29150488 32427238))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_68_p4 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15735099 17514478) (.lf 18393541 20460319)) (.spT (.lf 15650995 17414035) (.lf 18295228 20344130))) (.spC (.lf 29027817 32332134) (.lf 28942775 32218744))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_68_p5 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15552075 17303915) (.lf 18179595 20215491)) (.spT (.lf 15491384 17244333) (.lf 18108650 20144546))) (.spC (.lf 28802140 32101425) (.lf 28661504 31904536))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_68_p6 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15431307 17186165) (.lf 18038423 20075132)) (.spT (.lf 15341153 17088876) (.lf 21855121 21855121))) (.spC (.spT (.lf 27559439 27559439) (.lf 28641605 31911888)) (.spT (.lf 27460146 27460146) (.lf 28529833 31800115)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_68_p7 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15253096 17010830) (.lf 17911893 19949500)) (.spT (.lf 15171806 16922353) (.lf 17816432 19845361))) (.spC (.spT (.lf 27362311 27362311) (.lf 28446575 31712527)) (.spT (.lf 27265903 27265903) (.lf 28335564 31601516)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_68 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17399043 17399043) (.lf 19139981 21231200)) (.spT (.lf 17351509 17351509) (.lf 19102671 21193890))) (.lf 29997913 33326359)) (.spT (.spT (.lf 16336395 18133576) (.lf 19009624 21140958)) (.lf 29804033 33177202))) (.spT (.spC (.spT (.lf 16235663 18038160) (.lf 18935443 21033807)) (.spT (.lf 16119816 17905316) (.lf 18843255 20923181))) (.spC (.lf 29695884 33064497) (.lf 29695884 33064497)))) (.spC (.spT (.spC (.spT (.lf 16049438 17836055) (.lf 18760987 20840744)) (.spT (.lf 15971224 17759270) (.lf 18669559 20749317))) (.spC (.lf 29450965 32743451) (.lf 29450965 32743451))) (.spT (.spC (.spT (.lf 15890763 17685720) (.lf 18575503 20660703)) (.spT (.lf 15813623 17591955) (.lf 18485331 20552496))) (.spC (.lf 29193251 32527020) (.lf 29150488 32427238))))) (.spC (.spC (.spT (.spC (.spT (.lf 15735099 17514478) (.lf 18393541 20460319)) (.spT (.lf 15650995 17414035) (.lf 18295228 20344130))) (.spC (.lf 29027817 32332134) (.lf 28942775 32218744))) (.spT (.spC (.spT (.lf 15552075 17303915) (.lf 18179595 20215491)) (.spT (.lf 15491384 17244333) (.lf 18108650 20144546))) (.spC (.lf 28802140 32101425) (.lf 28661504 31904536)))) (.spC (.spT (.spC (.spT (.lf 15431307 17186165) (.lf 18038423 20075132)) (.spT (.lf 15341153 17088876) (.lf 21855121 21855121))) (.spC (.spT (.lf 27559439 27559439) (.lf 28641605 31911888)) (.spT (.lf 27460146 27460146) (.lf 28529833 31800115)))) (.spT (.spC (.spT (.lf 15253096 17010830) (.lf 17911893 19949500)) (.spT (.lf 15171806 16922353) (.lf 17816432 19845361))) (.spC (.spT (.lf 27362311 27362311) (.lf 28446575 31712527)) (.spT (.lf 27265903 27265903) (.lf 28335564 31601516))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩) (by decide +kernel) c4_B2a_sub_68_p0 c4_B2a_sub_68_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩) (by decide +kernel) c4_B2a_sub_68_p2 c4_B2a_sub_68_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩) (by decide +kernel) c4_B2a_sub_68_p4 c4_B2a_sub_68_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩) (by decide +kernel) c4_B2a_sub_68_p6 c4_B2a_sub_68_p7)))

private theorem c4_B2a_sub_69_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15091618 16839184) (.lf 21594708 21594708)) (.spT (.lf 15064984 16797061) (.lf 21510330 21510330))) (.spC (.spT (.lf 27170895 27170895) (.lf 28227372 31475375)) (.spT (.lf 27077257 27077257) (.lf 28144675 31406461)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_69_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14944984 16680274) (.lf 21427125 21427125)) (.spT (.lf 14847430 16591807) (.lf 21345071 21345071))) (.spC (.spT (.lf 26984963 26984963) (.lf 28048624 31294363)) (.spT (.lf 26893986 26893986) (.lf 27966570 31212309)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_69_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14799651 16523204) (.lf 21264143 21264143)) (.spT (.lf 14741868 16466481) (.lf 21184321 21184321))) (.spC (.spT (.lf 26804300 26804300) (.lf 27816531 31046119)) (.spT (.lf 26715880 26715880) (.lf 27735156 30964745)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_69_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 14706028 16435203) (.lf 14706028 16435203)) (.lf 21105583 21105583)) (.spT (.lf 14588559 16318656) (.lf 21027909 21027909))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_69_p4 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26628701 26628701) (.lf 27640563 30866246)) (.spT (.lf 26542740 26542740) (.lf 27559703 30785386))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_69_p5 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 14557362 16273771) (.lf 14557362 16273771)) (.lf 20951277 20951277)) (.spT (.spC (.lf 14507606 16224928) (.lf 14507606 16224928)) (.lf 20875668 20875668))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_69_p6 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26457972 26457972) (.lf 27488182 30713342)) (.spT (.lf 26374376 26374376) (.lf 27340900 30552671))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_69_p7 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14398894 16054187) (.lf 20801062 20801062)) (.spT (.spC (.lf 14349655 16006083) (.lf 14349655 16006083)) (.lf 20727442 20727442))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_69_p8 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26291929 26291929) (.lf 27307454 30528824)) (.spT (.lf 26210610 26210610) (.lf 27188033 30396135))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_69_p9 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14224888 15878293) (.lf 20654788 20654788)) (.spT (.spC (.lf 14221203 15868006) (.lf 14221203 15868006)) (.lf 20583083 20583083))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_69_p10 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26130398 26130398) (.lf 27101680 30305917)) (.spT (.lf 26051271 26051271) (.lf 27009093 30213329))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_69_p11 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 14145032 15780880) (.lf 14145032 15780880)) (.lf 20512309 20512309)) (.spT (.spC (.lf 14120097 15787591) (.lf 14071716 15732299)) (.lf 20442450 20442450))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_69_p12 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25973211 25973211) (.lf 26943345 30143999)) (.spT (.lf 25896197 25896197) (.lf 26851299 30051952))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_69 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15091618 16839184) (.lf 21594708 21594708)) (.spT (.lf 15064984 16797061) (.lf 21510330 21510330))) (.spC (.spT (.lf 27170895 27170895) (.lf 28227372 31475375)) (.spT (.lf 27077257 27077257) (.lf 28144675 31406461)))) (.spT (.spC (.spT (.lf 14944984 16680274) (.lf 21427125 21427125)) (.spT (.lf 14847430 16591807) (.lf 21345071 21345071))) (.spC (.spT (.lf 26984963 26984963) (.lf 28048624 31294363)) (.spT (.lf 26893986 26893986) (.lf 27966570 31212309))))) (.spC (.spT (.spC (.spT (.lf 14799651 16523204) (.lf 21264143 21264143)) (.spT (.lf 14741868 16466481) (.lf 21184321 21184321))) (.spC (.spT (.lf 26804300 26804300) (.lf 27816531 31046119)) (.spT (.lf 26715880 26715880) (.lf 27735156 30964745)))) (.spT (.spC (.spT (.spC (.lf 14706028 16435203) (.lf 14706028 16435203)) (.lf 21105583 21105583)) (.spT (.lf 14588559 16318656) (.lf 21027909 21027909))) (.spC (.spT (.lf 26628701 26628701) (.lf 27640563 30866246)) (.spT (.lf 26542740 26542740) (.lf 27559703 30785386)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 14557362 16273771) (.lf 14557362 16273771)) (.lf 20951277 20951277)) (.spT (.spC (.lf 14507606 16224928) (.lf 14507606 16224928)) (.lf 20875668 20875668))) (.spC (.spT (.lf 26457972 26457972) (.lf 27488182 30713342)) (.spT (.lf 26374376 26374376) (.lf 27340900 30552671)))) (.spT (.spC (.spT (.lf 14398894 16054187) (.lf 20801062 20801062)) (.spT (.spC (.lf 14349655 16006083) (.lf 14349655 16006083)) (.lf 20727442 20727442))) (.spC (.spT (.lf 26291929 26291929) (.lf 27307454 30528824)) (.spT (.lf 26210610 26210610) (.lf 27188033 30396135))))) (.spC (.spT (.spC (.spT (.lf 14224888 15878293) (.lf 20654788 20654788)) (.spT (.spC (.lf 14221203 15868006) (.lf 14221203 15868006)) (.lf 20583083 20583083))) (.spC (.spT (.lf 26130398 26130398) (.lf 27101680 30305917)) (.spT (.lf 26051271 26051271) (.lf 27009093 30213329)))) (.spT (.spC (.spT (.spC (.lf 14145032 15780880) (.lf 14145032 15780880)) (.lf 20512309 20512309)) (.spT (.spC (.lf 14120097 15787591) (.lf 14071716 15732299)) (.lf 20442450 20442450))) (.spC (.spT (.lf 25973211 25973211) (.lf 26943345 30143999)) (.spT (.lf 25896197 25896197) (.lf 26851299 30051952))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) c4_B2a_sub_69_p0 c4_B2a_sub_69_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) c4_B2a_sub_69_p2 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_69_p3 c4_B2a_sub_69_p4))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_69_p5 c4_B2a_sub_69_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_69_p7 c4_B2a_sub_69_p8)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_69_p9 c4_B2a_sub_69_p10) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_69_p11 c4_B2a_sub_69_p12))))

private theorem c4_B2a_sub_70_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 14040556 15677698) (.lf 14040556 15677698)) (.lf 20373488 20373488)) (.spT (.spC (.lf 13934908 15572998) (.lf 13934908 15572998)) (.lf 20305407 20305407))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_70_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25820211 25820211) (.lf 26763531 29955691)) (.spT (.lf 25745234 25745234) (.lf 26685046 29877206))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_70_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 13873836 15501113) (.lf 13873836 15501113)) (.lf 20238193 20238193)) (.spT (.spC (.lf 13819589 15448121) (.lf 13819589 15448121)) (.lf 20171829 20171829))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_70_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25671249 25671249) (.lf 26620138 29808350)) (.spT (.lf 25598236 25598236) (.lf 26542149 29730361))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_70_p4 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 13772678 15342451) (.lf 13772678 15342451)) (.lf 20106300 20106300)) (.spT (.spC (.lf 13732249 15303146) (.lf 13732249 15303146)) (.lf 20041591 20041591))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_70_p5 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25526179 25526179) (.lf 26457603 29641735)) (.spT (.lf 25455062 25455062) (.lf 26405776 29589908))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_70_p6 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 13689001 15260891) (.spT (.lf 13204809 13204809) (.lf 13648897 15287627))) (.lf 19977689 19977689)) (.spT (.spC (.lf 13615691 15181719) (.spT (.lf 13149582 13149582) (.lf 13602395 15234905))) (.lf 19914579 19914579))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_70_p7 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25384867 25384867) (.lf 26341674 29535089)) (.spT (.lf 25315579 25315579) (.lf 26251506 29432041))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_70 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 14040556 15677698) (.lf 14040556 15677698)) (.lf 20373488 20373488)) (.spT (.spC (.lf 13934908 15572998) (.lf 13934908 15572998)) (.lf 20305407 20305407))) (.spC (.spT (.lf 25820211 25820211) (.lf 26763531 29955691)) (.spT (.lf 25745234 25745234) (.lf 26685046 29877206)))) (.spT (.spC (.spT (.spC (.lf 13873836 15501113) (.lf 13873836 15501113)) (.lf 20238193 20238193)) (.spT (.spC (.lf 13819589 15448121) (.lf 13819589 15448121)) (.lf 20171829 20171829))) (.spC (.spT (.lf 25671249 25671249) (.lf 26620138 29808350)) (.spT (.lf 25598236 25598236) (.lf 26542149 29730361))))) (.spC (.spT (.spC (.spT (.spC (.lf 13772678 15342451) (.lf 13772678 15342451)) (.lf 20106300 20106300)) (.spT (.spC (.lf 13732249 15303146) (.lf 13732249 15303146)) (.lf 20041591 20041591))) (.spC (.spT (.lf 25526179 25526179) (.lf 26457603 29641735)) (.spT (.lf 25455062 25455062) (.lf 26405776 29589908)))) (.spT (.spC (.spT (.spC (.lf 13689001 15260891) (.spT (.lf 13204809 13204809) (.lf 13648897 15287627))) (.lf 19977689 19977689)) (.spT (.spC (.lf 13615691 15181719) (.spT (.lf 13149582 13149582) (.lf 13602395 15234905))) (.lf 19914579 19914579))) (.spC (.spT (.lf 25384867 25384867) (.lf 26341674 29535089)) (.spT (.lf 25315579 25315579) (.lf 26251506 29432041)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_70_p0 c4_B2a_sub_70_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_70_p2 c4_B2a_sub_70_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_70_p4 c4_B2a_sub_70_p5) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_70_p6 c4_B2a_sub_70_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17399043 17399043) (.lf 19139981 21231200)) (.spT (.lf 17351509 17351509) (.lf 19102671 21193890))) (.lf 29997913 33326359)) (.spT (.spT (.lf 16336395 18133576) (.lf 19009624 21140958)) (.lf 29804033 33177202))) (.spT (.spC (.spT (.lf 16235663 18038160) (.lf 18935443 21033807)) (.spT (.lf 16119816 17905316) (.lf 18843255 20923181))) (.spC (.lf 29695884 33064497) (.lf 29695884 33064497)))) (.spC (.spT (.spC (.spT (.lf 16049438 17836055) (.lf 18760987 20840744)) (.spT (.lf 15971224 17759270) (.lf 18669559 20749317))) (.spC (.lf 29450965 32743451) (.lf 29450965 32743451))) (.spT (.spC (.spT (.lf 15890763 17685720) (.lf 18575503 20660703)) (.spT (.lf 15813623 17591955) (.lf 18485331 20552496))) (.spC (.lf 29193251 32527020) (.lf 29150488 32427238))))) (.spC (.spC (.spT (.spC (.spT (.lf 15735099 17514478) (.lf 18393541 20460319)) (.spT (.lf 15650995 17414035) (.lf 18295228 20344130))) (.spC (.lf 29027817 32332134) (.lf 28942775 32218744))) (.spT (.spC (.spT (.lf 15552075 17303915) (.lf 18179595 20215491)) (.spT (.lf 15491384 17244333) (.lf 18108650 20144546))) (.spC (.lf 28802140 32101425) (.lf 28661504 31904536)))) (.spC (.spT (.spC (.spT (.lf 15431307 17186165) (.lf 18038423 20075132)) (.spT (.lf 15341153 17088876) (.lf 21855121 21855121))) (.spC (.spT (.lf 27559439 27559439) (.lf 28641605 31911888)) (.spT (.lf 27460146 27460146) (.lf 28529833 31800115)))) (.spT (.spC (.spT (.lf 15253096 17010830) (.lf 17911893 19949500)) (.spT (.lf 15171806 16922353) (.lf 17816432 19845361))) (.spC (.spT (.lf 27362311 27362311) (.lf 28446575 31712527)) (.spT (.lf 27265903 27265903) (.lf 28335564 31601516))))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15091618 16839184) (.lf 21594708 21594708)) (.spT (.lf 15064984 16797061) (.lf 21510330 21510330))) (.spC (.spT (.lf 27170895 27170895) (.lf 28227372 31475375)) (.spT (.lf 27077257 27077257) (.lf 28144675 31406461)))) (.spT (.spC (.spT (.lf 14944984 16680274) (.lf 21427125 21427125)) (.spT (.lf 14847430 16591807) (.lf 21345071 21345071))) (.spC (.spT (.lf 26984963 26984963) (.lf 28048624 31294363)) (.spT (.lf 26893986 26893986) (.lf 27966570 31212309))))) (.spC (.spT (.spC (.spT (.lf 14799651 16523204) (.lf 21264143 21264143)) (.spT (.lf 14741868 16466481) (.lf 21184321 21184321))) (.spC (.spT (.lf 26804300 26804300) (.lf 27816531 31046119)) (.spT (.lf 26715880 26715880) (.lf 27735156 30964745)))) (.spT (.spC (.spT (.spC (.lf 14706028 16435203) (.lf 14706028 16435203)) (.lf 21105583 21105583)) (.spT (.lf 14588559 16318656) (.lf 21027909 21027909))) (.spC (.spT (.lf 26628701 26628701) (.lf 27640563 30866246)) (.spT (.lf 26542740 26542740) (.lf 27559703 30785386)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 14557362 16273771) (.lf 14557362 16273771)) (.lf 20951277 20951277)) (.spT (.spC (.lf 14507606 16224928) (.lf 14507606 16224928)) (.lf 20875668 20875668))) (.spC (.spT (.lf 26457972 26457972) (.lf 27488182 30713342)) (.spT (.lf 26374376 26374376) (.lf 27340900 30552671)))) (.spT (.spC (.spT (.lf 14398894 16054187) (.lf 20801062 20801062)) (.spT (.spC (.lf 14349655 16006083) (.lf 14349655 16006083)) (.lf 20727442 20727442))) (.spC (.spT (.lf 26291929 26291929) (.lf 27307454 30528824)) (.spT (.lf 26210610 26210610) (.lf 27188033 30396135))))) (.spC (.spT (.spC (.spT (.lf 14224888 15878293) (.lf 20654788 20654788)) (.spT (.spC (.lf 14221203 15868006) (.lf 14221203 15868006)) (.lf 20583083 20583083))) (.spC (.spT (.lf 26130398 26130398) (.lf 27101680 30305917)) (.spT (.lf 26051271 26051271) (.lf 27009093 30213329)))) (.spT (.spC (.spT (.spC (.lf 14145032 15780880) (.lf 14145032 15780880)) (.lf 20512309 20512309)) (.spT (.spC (.lf 14120097 15787591) (.lf 14071716 15732299)) (.lf 20442450 20442450))) (.spC (.spT (.lf 25973211 25973211) (.lf 26943345 30143999)) (.spT (.lf 25896197 25896197) (.lf 26851299 30051952))))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 14040556 15677698) (.lf 14040556 15677698)) (.lf 20373488 20373488)) (.spT (.spC (.lf 13934908 15572998) (.lf 13934908 15572998)) (.lf 20305407 20305407))) (.spC (.spT (.lf 25820211 25820211) (.lf 26763531 29955691)) (.spT (.lf 25745234 25745234) (.lf 26685046 29877206)))) (.spT (.spC (.spT (.spC (.lf 13873836 15501113) (.lf 13873836 15501113)) (.lf 20238193 20238193)) (.spT (.spC (.lf 13819589 15448121) (.lf 13819589 15448121)) (.lf 20171829 20171829))) (.spC (.spT (.lf 25671249 25671249) (.lf 26620138 29808350)) (.spT (.lf 25598236 25598236) (.lf 26542149 29730361))))) (.spC (.spT (.spC (.spT (.spC (.lf 13772678 15342451) (.lf 13772678 15342451)) (.lf 20106300 20106300)) (.spT (.spC (.lf 13732249 15303146) (.lf 13732249 15303146)) (.lf 20041591 20041591))) (.spC (.spT (.lf 25526179 25526179) (.lf 26457603 29641735)) (.spT (.lf 25455062 25455062) (.lf 26405776 29589908)))) (.spT (.spC (.spT (.spC (.lf 13689001 15260891) (.spT (.lf 13204809 13204809) (.lf 13648897 15287627))) (.lf 19977689 19977689)) (.spT (.spC (.lf 13615691 15181719) (.spT (.lf 13149582 13149582) (.lf 13602395 15234905))) (.lf 19914579 19914579))) (.spC (.spT (.lf 25384867 25384867) (.lf 26341674 29535089)) (.spT (.lf 25315579 25315579) (.lf 26251506 29432041)))))) = true) :=
  ⟨c4_B2a_sub_68, c4_B2a_sub_69, c4_B2a_sub_70⟩
