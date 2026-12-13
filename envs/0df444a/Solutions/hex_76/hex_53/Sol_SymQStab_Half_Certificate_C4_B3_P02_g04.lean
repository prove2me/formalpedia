-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P02_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:33:06.041319+00:00
-- url     : https://prove2.me/submissions/03083223-e89a-447e-a68a-971380569bbf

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

private theorem c4_B3_sub_59_p0 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12341891 14650576) (.lf 14764132 17534195)) (.spT (.lf 12311848 14600091) (.lf 14728192 17476691))) (.lf 24496670 29145195)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_59_p1 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12281804 14558060) (.lf 14692252 17427641)) (.spT (.lf 12245892 14509171) (.lf 14649292 17370361))) (.lf 24439353 29007694)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_59_p2 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12216036 14469777) (.lf 14613575 17323991)) (.spT (.spC (.lf 12186226 14426817) (.lf 12186226 14426817)) (.lf 14577915 17274066))) (.lf 24344072 28880293)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_59_p3 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 12150594 14386604) (.lf 12150594 14386604)) (.lf 14535290 17225527)) (.spT (.lf 12070171 14278652) (.lf 14506873 17168693))) (.lf 24249163 28753352)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_59_p4 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12034921 14242069) (.lf 14464506 17123669)) (.spT (.spC (.lf 12005510 14199623) (.lf 12005510 14199623)) (.lf 14429158 17074182))) (.spC (.lf 24206485 28687262) (.lf 24206485 28687262))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_59_p5 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 11983874 14164892) (.lf 11983874 14164892)) (.lf 14403154 17034270)) (.spT (.spC (.lf 11948867 14117176) (.lf 11948867 14117176)) (.lf 14361080 16978173))) (.spC (.lf 24135637 28557263) (.lf 24135637 28557263))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_59_p6 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 11919718 14080863) (.lf 11896437 14045942)) (.lf 14326046 16934880)) (.spT (.spC (.lf 11840619 13981683) (.lf 11840619 13981683)) (.lf 14298106 16885986))) (.spC (.lf 24041540 28440888) (.lf 24041540 28440888))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_59_p7 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 11807217 13943483) (.lf 11807217 13943483)) (.lf 14257772 16839593)) (.spT (.spC (.lf 11784291 13907579) (.lf 11784291 13907579)) (.lf 14230087 16798065))) (.spC (.lf 23947811 28306280) (.lf 23947811 28306280))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_59 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12341891 14650576) (.lf 14764132 17534195)) (.spT (.lf 12311848 14600091) (.lf 14728192 17476691))) (.lf 24496670 29145195)) (.spT (.spC (.spT (.lf 12281804 14558060) (.lf 14692252 17427641)) (.spT (.lf 12245892 14509171) (.lf 14649292 17370361))) (.lf 24439353 29007694))) (.spC (.spT (.spC (.spT (.lf 12216036 14469777) (.lf 14613575 17323991)) (.spT (.spC (.lf 12186226 14426817) (.lf 12186226 14426817)) (.lf 14577915 17274066))) (.lf 24344072 28880293)) (.spT (.spC (.spT (.spC (.lf 12150594 14386604) (.lf 12150594 14386604)) (.lf 14535290 17225527)) (.spT (.lf 12070171 14278652) (.lf 14506873 17168693))) (.lf 24249163 28753352)))) (.spC (.spC (.spT (.spC (.spT (.lf 12034921 14242069) (.lf 14464506 17123669)) (.spT (.spC (.lf 12005510 14199623) (.lf 12005510 14199623)) (.lf 14429158 17074182))) (.spC (.lf 24206485 28687262) (.lf 24206485 28687262))) (.spT (.spC (.spT (.spC (.lf 11983874 14164892) (.lf 11983874 14164892)) (.lf 14403154 17034270)) (.spT (.spC (.lf 11948867 14117176) (.lf 11948867 14117176)) (.lf 14361080 16978173))) (.spC (.lf 24135637 28557263) (.lf 24135637 28557263)))) (.spC (.spT (.spC (.spT (.spC (.lf 11919718 14080863) (.lf 11896437 14045942)) (.lf 14326046 16934880)) (.spT (.spC (.lf 11840619 13981683) (.lf 11840619 13981683)) (.lf 14298106 16885986))) (.spC (.lf 24041540 28440888) (.lf 24041540 28440888))) (.spT (.spC (.spT (.spC (.lf 11807217 13943483) (.lf 11807217 13943483)) (.lf 14257772 16839593)) (.spT (.spC (.lf 11784291 13907579) (.lf 11784291 13907579)) (.lf 14230087 16798065))) (.spC (.lf 23947811 28306280) (.lf 23947811 28306280)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) c4_B3_sub_59_p0 c4_B3_sub_59_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) c4_B3_sub_59_p2 c4_B3_sub_59_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) c4_B3_sub_59_p4 c4_B3_sub_59_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) c4_B3_sub_59_p6 c4_B3_sub_59_p7)))

private theorem c4_B3_sub_60_p0 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 11755300 13865459) (.spT (.lf 11652986 11652986) (.lf 11761040 13871199))) (.lf 14195079 16748835)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_60_p1 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11634603 11634603) (.lf 11743798 13846690)) (.spT (.lf 11616306 11616306) (.lf 11726612 13829504))) (.lf 14167355 16707248)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_60_p2 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 23856652 28194082) (.lf 23856652 28194082)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_60_p3 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11598095 11598095) (.lf 11710711 13805382)) (.spT (.lf 11579969 11579969) (.lf 11693565 13782520))) (.lf 14134334 16659272)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_60_p4 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11561928 11561928) (.lf 11682267 13766795)) (.spT (.lf 11543970 11543970) (.lf 11665171 13744001))) (.lf 14093126 16618064)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_60_p5 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 23837582 28152971) (.lf 23791024 28083134)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_60_p6 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11526096 11526096) (.lf 11648097 13724141)) (.spT (.lf 11508304 11508304) (.lf 11636722 13701391))) (.lf 14065627 16569846)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_60_p7 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11490594 11490594) (.lf 11619737 13684090)) (.spT (.lf 11472966 11472966) (.lf 11602708 13661384))) (.lf 14038235 16535607)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_60_p8 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 23767904 28043644) (.lf 23721482 27974011)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_60_p9 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11455419 11455419) (.lf 11591399 13642856)) (.spT (.lf 11437952 11437952) (.lf 11568738 13625860))) (.lf 14010844 16494474)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_60_p10 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11420566 11420566) (.lf 11557506 13603399)) (.spT (.lf 11403258 11403258) (.lf 11546208 13580803))) (.lf 13969876 16446679)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_60_p11 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 23698407 27934722) (.lf 23652121 27888436)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_60 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 11755300 13865459) (.spT (.lf 11652986 11652986) (.lf 11761040 13871199))) (.lf 14195079 16748835)) (.spT (.spC (.spT (.lf 11634603 11634603) (.lf 11743798 13846690)) (.spT (.lf 11616306 11616306) (.lf 11726612 13829504))) (.lf 14167355 16707248))) (.spC (.lf 23856652 28194082) (.lf 23856652 28194082))) (.spT (.spC (.spT (.spC (.spT (.lf 11598095 11598095) (.lf 11710711 13805382)) (.spT (.lf 11579969 11579969) (.lf 11693565 13782520))) (.lf 14134334 16659272)) (.spT (.spC (.spT (.lf 11561928 11561928) (.lf 11682267 13766795)) (.spT (.lf 11543970 11543970) (.lf 11665171 13744001))) (.lf 14093126 16618064))) (.spC (.lf 23837582 28152971) (.lf 23791024 28083134)))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11526096 11526096) (.lf 11648097 13724141)) (.spT (.lf 11508304 11508304) (.lf 11636722 13701391))) (.lf 14065627 16569846)) (.spT (.spC (.spT (.lf 11490594 11490594) (.lf 11619737 13684090)) (.spT (.lf 11472966 11472966) (.lf 11602708 13661384))) (.lf 14038235 16535607))) (.spC (.lf 23767904 28043644) (.lf 23721482 27974011))) (.spT (.spC (.spT (.spC (.spT (.lf 11455419 11455419) (.lf 11591399 13642856)) (.spT (.lf 11437952 11437952) (.lf 11568738 13625860))) (.lf 14010844 16494474)) (.spT (.spC (.spT (.lf 11420566 11420566) (.lf 11557506 13603399)) (.spT (.lf 11403258 11403258) (.lf 11546208 13580803))) (.lf 13969876 16446679))) (.spC (.lf 23698407 27934722) (.lf 23652121 27888436))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩) (by decide +kernel) c4_B3_sub_60_p0 c4_B3_sub_60_p1) c4_B3_sub_60_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩) (by decide +kernel) c4_B3_sub_60_p3 c4_B3_sub_60_p4) c4_B3_sub_60_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩) (by decide +kernel) c4_B3_sub_60_p6 c4_B3_sub_60_p7) c4_B3_sub_60_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩) (by decide +kernel) c4_B3_sub_60_p9 c4_B3_sub_60_p10) c4_B3_sub_60_p11)))

private theorem c4_B3_sub_61_p0 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11386030 11386030) (.lf 11523564 13558767)) (.spT (.lf 11368880 11368880) (.lf 11512289 13536216))) (.lf 13942479 16402109)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_61_p1 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11351808 11351808) (.lf 11491630 13520807)) (.spT (.lf 11334813 11334813) (.lf 11480430 13504007))) (.lf 18033085 18033085)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_61_p2 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 23605780 27811244) (.spT (.lf 23384912 23384912) (.lf 23594253 27788192))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_61_p3 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11317895 11317895) (.lf 11463605 13482899)) (.spT (.lf 11301053 11301053) (.lf 11452432 13460553))) (.lf 17996378 17996378)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_61_p4 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11284287 11284287) (.lf 11441215 13447779)) (.spT (.lf 11267596 11267596) (.lf 11424488 13425476))) (.lf 17960041 17960041)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_61_p5 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 23525214 27700225) (.spT (.lf 23307328 23307328) (.lf 23525214 27688738))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_61_p6 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11250981 11250981) (.lf 11407886 13406772)) (.spT (.lf 11234439 11234439) (.lf 11396756 13384512))) (.lf 17924070 17924070)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_61_p7 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11217971 11217971) (.lf 11380021 13366425)) (.spT (.lf 11201577 11201577) (.lf 11368919 13349772))) (.lf 17888460 17888460)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_61_p8 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 23445157 27598973) (.spT (.lf 23231416 23231416) (.lf 23468053 27598973))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_61_p9 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11185255 11185255) (.lf 11352287 13329455)) (.spT (.lf 11169006 11169006) (.lf 11341206 13312833))) (.lf 17853207 17853207)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_61_p10 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11152829 11152829) (.lf 11336911 13295910)) (.spT (.lf 11136724 11136724) (.lf 11314897 13273896))) (.lf 17818305 17818305)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_61_p11 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 23376537 27500519) (.spT (.lf 23157135 23157135) (.lf 23399366 27511933))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_61 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11386030 11386030) (.lf 11523564 13558767)) (.spT (.lf 11368880 11368880) (.lf 11512289 13536216))) (.lf 13942479 16402109)) (.spT (.spC (.spT (.lf 11351808 11351808) (.lf 11491630 13520807)) (.spT (.lf 11334813 11334813) (.lf 11480430 13504007))) (.lf 18033085 18033085))) (.spC (.lf 23605780 27811244) (.spT (.lf 23384912 23384912) (.lf 23594253 27788192)))) (.spT (.spC (.spT (.spC (.spT (.lf 11317895 11317895) (.lf 11463605 13482899)) (.spT (.lf 11301053 11301053) (.lf 11452432 13460553))) (.lf 17996378 17996378)) (.spT (.spC (.spT (.lf 11284287 11284287) (.lf 11441215 13447779)) (.spT (.lf 11267596 11267596) (.lf 11424488 13425476))) (.lf 17960041 17960041))) (.spC (.lf 23525214 27700225) (.spT (.lf 23307328 23307328) (.lf 23525214 27688738))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11250981 11250981) (.lf 11407886 13406772)) (.spT (.lf 11234439 11234439) (.lf 11396756 13384512))) (.lf 17924070 17924070)) (.spT (.spC (.spT (.lf 11217971 11217971) (.lf 11380021 13366425)) (.spT (.lf 11201577 11201577) (.lf 11368919 13349772))) (.lf 17888460 17888460))) (.spC (.lf 23445157 27598973) (.spT (.lf 23231416 23231416) (.lf 23468053 27598973)))) (.spT (.spC (.spT (.spC (.spT (.lf 11185255 11185255) (.lf 11352287 13329455)) (.spT (.lf 11169006 11169006) (.lf 11341206 13312833))) (.lf 17853207 17853207)) (.spT (.spC (.spT (.lf 11152829 11152829) (.lf 11336911 13295910)) (.spT (.lf 11136724 11136724) (.lf 11314897 13273896))) (.lf 17818305 17818305))) (.spC (.lf 23376537 27500519) (.spT (.lf 23157135 23157135) (.lf 23399366 27511933)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩) (by decide +kernel) c4_B3_sub_61_p0 c4_B3_sub_61_p1) c4_B3_sub_61_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩) (by decide +kernel) c4_B3_sub_61_p3 c4_B3_sub_61_p4) c4_B3_sub_61_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩) (by decide +kernel) c4_B3_sub_61_p6 c4_B3_sub_61_p7) c4_B3_sub_61_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩) (by decide +kernel) c4_B3_sub_61_p9 c4_B3_sub_61_p10) c4_B3_sub_61_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12341891 14650576) (.lf 14764132 17534195)) (.spT (.lf 12311848 14600091) (.lf 14728192 17476691))) (.lf 24496670 29145195)) (.spT (.spC (.spT (.lf 12281804 14558060) (.lf 14692252 17427641)) (.spT (.lf 12245892 14509171) (.lf 14649292 17370361))) (.lf 24439353 29007694))) (.spC (.spT (.spC (.spT (.lf 12216036 14469777) (.lf 14613575 17323991)) (.spT (.spC (.lf 12186226 14426817) (.lf 12186226 14426817)) (.lf 14577915 17274066))) (.lf 24344072 28880293)) (.spT (.spC (.spT (.spC (.lf 12150594 14386604) (.lf 12150594 14386604)) (.lf 14535290 17225527)) (.spT (.lf 12070171 14278652) (.lf 14506873 17168693))) (.lf 24249163 28753352)))) (.spC (.spC (.spT (.spC (.spT (.lf 12034921 14242069) (.lf 14464506 17123669)) (.spT (.spC (.lf 12005510 14199623) (.lf 12005510 14199623)) (.lf 14429158 17074182))) (.spC (.lf 24206485 28687262) (.lf 24206485 28687262))) (.spT (.spC (.spT (.spC (.lf 11983874 14164892) (.lf 11983874 14164892)) (.lf 14403154 17034270)) (.spT (.spC (.lf 11948867 14117176) (.lf 11948867 14117176)) (.lf 14361080 16978173))) (.spC (.lf 24135637 28557263) (.lf 24135637 28557263)))) (.spC (.spT (.spC (.spT (.spC (.lf 11919718 14080863) (.lf 11896437 14045942)) (.lf 14326046 16934880)) (.spT (.spC (.lf 11840619 13981683) (.lf 11840619 13981683)) (.lf 14298106 16885986))) (.spC (.lf 24041540 28440888) (.lf 24041540 28440888))) (.spT (.spC (.spT (.spC (.lf 11807217 13943483) (.lf 11807217 13943483)) (.lf 14257772 16839593)) (.spT (.spC (.lf 11784291 13907579) (.lf 11784291 13907579)) (.lf 14230087 16798065))) (.spC (.lf 23947811 28306280) (.lf 23947811 28306280)))))) = true) ∧
    (evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 11755300 13865459) (.spT (.lf 11652986 11652986) (.lf 11761040 13871199))) (.lf 14195079 16748835)) (.spT (.spC (.spT (.lf 11634603 11634603) (.lf 11743798 13846690)) (.spT (.lf 11616306 11616306) (.lf 11726612 13829504))) (.lf 14167355 16707248))) (.spC (.lf 23856652 28194082) (.lf 23856652 28194082))) (.spT (.spC (.spT (.spC (.spT (.lf 11598095 11598095) (.lf 11710711 13805382)) (.spT (.lf 11579969 11579969) (.lf 11693565 13782520))) (.lf 14134334 16659272)) (.spT (.spC (.spT (.lf 11561928 11561928) (.lf 11682267 13766795)) (.spT (.lf 11543970 11543970) (.lf 11665171 13744001))) (.lf 14093126 16618064))) (.spC (.lf 23837582 28152971) (.lf 23791024 28083134)))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11526096 11526096) (.lf 11648097 13724141)) (.spT (.lf 11508304 11508304) (.lf 11636722 13701391))) (.lf 14065627 16569846)) (.spT (.spC (.spT (.lf 11490594 11490594) (.lf 11619737 13684090)) (.spT (.lf 11472966 11472966) (.lf 11602708 13661384))) (.lf 14038235 16535607))) (.spC (.lf 23767904 28043644) (.lf 23721482 27974011))) (.spT (.spC (.spT (.spC (.spT (.lf 11455419 11455419) (.lf 11591399 13642856)) (.spT (.lf 11437952 11437952) (.lf 11568738 13625860))) (.lf 14010844 16494474)) (.spT (.spC (.spT (.lf 11420566 11420566) (.lf 11557506 13603399)) (.spT (.lf 11403258 11403258) (.lf 11546208 13580803))) (.lf 13969876 16446679))) (.spC (.lf 23698407 27934722) (.lf 23652121 27888436))))) = true) ∧
    (evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11386030 11386030) (.lf 11523564 13558767)) (.spT (.lf 11368880 11368880) (.lf 11512289 13536216))) (.lf 13942479 16402109)) (.spT (.spC (.spT (.lf 11351808 11351808) (.lf 11491630 13520807)) (.spT (.lf 11334813 11334813) (.lf 11480430 13504007))) (.lf 18033085 18033085))) (.spC (.lf 23605780 27811244) (.spT (.lf 23384912 23384912) (.lf 23594253 27788192)))) (.spT (.spC (.spT (.spC (.spT (.lf 11317895 11317895) (.lf 11463605 13482899)) (.spT (.lf 11301053 11301053) (.lf 11452432 13460553))) (.lf 17996378 17996378)) (.spT (.spC (.spT (.lf 11284287 11284287) (.lf 11441215 13447779)) (.spT (.lf 11267596 11267596) (.lf 11424488 13425476))) (.lf 17960041 17960041))) (.spC (.lf 23525214 27700225) (.spT (.lf 23307328 23307328) (.lf 23525214 27688738))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11250981 11250981) (.lf 11407886 13406772)) (.spT (.lf 11234439 11234439) (.lf 11396756 13384512))) (.lf 17924070 17924070)) (.spT (.spC (.spT (.lf 11217971 11217971) (.lf 11380021 13366425)) (.spT (.lf 11201577 11201577) (.lf 11368919 13349772))) (.lf 17888460 17888460))) (.spC (.lf 23445157 27598973) (.spT (.lf 23231416 23231416) (.lf 23468053 27598973)))) (.spT (.spC (.spT (.spC (.spT (.lf 11185255 11185255) (.lf 11352287 13329455)) (.spT (.lf 11169006 11169006) (.lf 11341206 13312833))) (.lf 17853207 17853207)) (.spT (.spC (.spT (.lf 11152829 11152829) (.lf 11336911 13295910)) (.spT (.lf 11136724 11136724) (.lf 11314897 13273896))) (.lf 17818305 17818305))) (.spC (.lf 23376537 27500519) (.spT (.lf 23157135 23157135) (.lf 23399366 27511933)))))) = true) :=
  ⟨c4_B3_sub_59, c4_B3_sub_60, c4_B3_sub_61⟩
