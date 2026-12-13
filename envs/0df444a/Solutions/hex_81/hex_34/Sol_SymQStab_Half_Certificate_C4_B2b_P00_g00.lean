-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P00_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:16:53.358357+00:00
-- url     : https://prove2.me/submissions/e47e578b-c95b-4491-b490-32b78dac09df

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

theorem c4_B2b_bot_s0_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B2b_sub_1_p0 :
    evalC4Tree fn4_B2b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 16231933 20514362) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_1_p1 :
    evalC4Tree fn4_B2b_s0_0 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 15548337 19630641) (.spC (.lf 15275026 19296595) (.spC (.lf 15125856 19117590) (.spC (.spT (.lf 12822718 12822718) (.lf 15096198 19073103)) (.spT (.lf 12746237 12746237) (.lf 15037343 18992178)))))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_1_p2 :
    evalC4Tree fn4_B2b_s0_0 ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12671116 12671116) (.lf 14968047 18901787)) (.spT (.lf 12597318 12597318) (.lf 14909749 18828914))) (.spC (.spT (.lf 12524809 12524809) (.lf 14837103 18741751)) (.spT (.lf 12453556 12453556) (.lf 14779258 18669445)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_1_p3 :
    evalC4Tree fn4_B2b_s0_0 ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12383526 12383526) (.lf 14714475 18590169)) (.spT (.lf 12314688 12314688) (.lf 14657109 18511290))) (.spC (.spT (.lf 12247012 12247012) (.lf 14592833 18439805)) (.spT (.lf 12180469 12180469) (.lf 14535886 18354384)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_1_p4 :
    evalC4Tree fn4_B2b_s0_0 ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12115030 12115030) (.lf 14479564 18291266)) (.spT (.lf 12050668 12050668) (.lf 14423058 18213571))) (.spC (.spT (.lf 11987357 11987357) (.lf 14367046 18143515)) (.spT (.lf 11925072 11925072) (.lf 14311034 18073500)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_1_p5 :
    evalC4Tree fn4_B2b_s0_0 ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11863786 11863786) (.lf 14255428 18004013)) (.spT (.lf 11803478 11803478) (.lf 14206799 17941489))) (.spC (.spT (.lf 11744123 11744123) (.lf 14158264 17879046)) (.spT (.lf 11685699 11685699) (.lf 14103066 17810049)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_1_p6 :
    evalC4Tree fn4_B2b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 31261769 39701061) (.spC (.lf 30040607 38235665) (.spC (.lf 29571222 37531589) (.spC (.lf 29340197 37242807) (.lf 29340197 37242807))))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_1_p7 :
    evalC4Tree fn4_B2b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.lf 53711111 68669014) (.spC (.lf 52452257 67200350) (.spC (.lf 52042474 66483230) (.spC (.lf 51839183 66229116) (.lf 51839183 66229116))))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_1_p8 :
    evalC4Tree fn4_B2b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.lf 98179076 127336285) (.spC (.lf 97028540 125802237) (.spC (.lf 96649522 125233710) (.lf 96649522 125233710)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_1_p9 :
    evalC4Tree fn4_B2b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.lf 185461448 247421954) (.spC (.lf 184374760 245973037) (.lf 184374760 245973037))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_1_p10 :
    evalC4Tree fn4_B2b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.lf 354027661 499332927) (.lf 354027661 499332927)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_1_p11 :
    evalC4Tree fn4_B2b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 667724039 1051482813) (.lf 667724039 1051482813)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_1_p12 :
    evalC4Tree fn4_B2b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.lf 1218662513 2352639675) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_1 :
    evalC4Tree fn4_B2b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 16231933 20514362) (.spC (.spC (.lf 15548337 19630641) (.spC (.lf 15275026 19296595) (.spC (.lf 15125856 19117590) (.spC (.spT (.lf 12822718 12822718) (.lf 15096198 19073103)) (.spT (.lf 12746237 12746237) (.lf 15037343 18992178)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12671116 12671116) (.lf 14968047 18901787)) (.spT (.lf 12597318 12597318) (.lf 14909749 18828914))) (.spC (.spT (.lf 12524809 12524809) (.lf 14837103 18741751)) (.spT (.lf 12453556 12453556) (.lf 14779258 18669445)))) (.spC (.spC (.spT (.lf 12383526 12383526) (.lf 14714475 18590169)) (.spT (.lf 12314688 12314688) (.lf 14657109 18511290))) (.spC (.spT (.lf 12247012 12247012) (.lf 14592833 18439805)) (.spT (.lf 12180469 12180469) (.lf 14535886 18354384))))) (.spC (.spC (.spC (.spT (.lf 12115030 12115030) (.lf 14479564 18291266)) (.spT (.lf 12050668 12050668) (.lf 14423058 18213571))) (.spC (.spT (.lf 11987357 11987357) (.lf 14367046 18143515)) (.spT (.lf 11925072 11925072) (.lf 14311034 18073500)))) (.spC (.spC (.spT (.lf 11863786 11863786) (.lf 14255428 18004013)) (.spT (.lf 11803478 11803478) (.lf 14206799 17941489))) (.spC (.spT (.lf 11744123 11744123) (.lf 14158264 17879046)) (.spT (.lf 11685699 11685699) (.lf 14103066 17810049)))))))) (.spC (.lf 31261769 39701061) (.spC (.lf 30040607 38235665) (.spC (.lf 29571222 37531589) (.spC (.lf 29340197 37242807) (.lf 29340197 37242807)))))) (.spC (.lf 53711111 68669014) (.spC (.lf 52452257 67200350) (.spC (.lf 52042474 66483230) (.spC (.lf 51839183 66229116) (.lf 51839183 66229116)))))) (.spC (.lf 98179076 127336285) (.spC (.lf 97028540 125802237) (.spC (.lf 96649522 125233710) (.lf 96649522 125233710))))) (.spC (.lf 185461448 247421954) (.spC (.lf 184374760 245973037) (.lf 184374760 245973037)))) (.spC (.lf 354027661 499332927) (.lf 354027661 499332927))) (.spC (.lf 667724039 1051482813) (.lf 667724039 1051482813))) (.lf 1218662513 2352639675)) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩) (by decide +kernel) c4_B2b_sub_1_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩) (by decide +kernel) c4_B2b_sub_1_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩) (by decide +kernel) c4_B2b_sub_1_p2 c4_B2b_sub_1_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩) (by decide +kernel) c4_B2b_sub_1_p4 c4_B2b_sub_1_p5)))) c4_B2b_sub_1_p6) c4_B2b_sub_1_p7) c4_B2b_sub_1_p8) c4_B2b_sub_1_p9) c4_B2b_sub_1_p10) c4_B2b_sub_1_p11) c4_B2b_sub_1_p12)

theorem c4_B2b_bot_s0_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B2b_sub_3_p0 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spC (.lf 16730980 21157207) (.lf 16730980 21157207)) (.lf 16698366 21075672)) (.spC (.lf 24208637 30663251) (.lf 24208637 30663251))) (.spT (.lf 18682036 18682036) (.lf 20254537 25610808))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_3_p1 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18466769 18466769) (.lf 20057882 25354849)) (.spT (.lf 18258375 18258375) (.lf 19901790 25140221))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_3_p2 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 18056529 18056529) (.lf 19707596 24889061)) (.spT (.lf 17860930 17860930) (.lf 19554230 24678182))) (.spC (.spT (.lf 15613065 19694733) (.lf 19402643 24469602)) (.spT (.lf 15476374 19510046) (.lf 19232776 24243112)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_3_p3 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 15285042 19271191) (.lf 19087663 24043107)) (.spT (.lf 15166208 19048812) (.lf 18939265 23857610))) (.spC (.spT (.lf 14974575 18883405) (.lf 18791624 23654716)) (.spT (.lf 14872509 18732950) (.lf 18663540 23471740)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_3_p4 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14757362 18516339) (.lf 18519042 23290779)) (.spT (.lf 14642519 18373348) (.lf 18374925 23110633))) (.spC (.spT (.lf 14414063 18097117) (.lf 18267327 22949376)) (.spT (.lf 14308902 17963705) (.lf 18134054 22780563)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_3 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 16730980 21157207) (.lf 16730980 21157207)) (.lf 16698366 21075672)) (.spC (.lf 24208637 30663251) (.lf 24208637 30663251))) (.spT (.lf 18682036 18682036) (.lf 20254537 25610808))) (.spC (.spT (.lf 18466769 18466769) (.lf 20057882 25354849)) (.spT (.lf 18258375 18258375) (.lf 19901790 25140221)))) (.spC (.spC (.spT (.lf 18056529 18056529) (.lf 19707596 24889061)) (.spT (.lf 17860930 17860930) (.lf 19554230 24678182))) (.spC (.spT (.lf 15613065 19694733) (.lf 19402643 24469602)) (.spT (.lf 15476374 19510046) (.lf 19232776 24243112))))) (.spC (.spC (.spC (.spT (.lf 15285042 19271191) (.lf 19087663 24043107)) (.spT (.lf 15166208 19048812) (.lf 18939265 23857610))) (.spC (.spT (.lf 14974575 18883405) (.lf 18791624 23654716)) (.spT (.lf 14872509 18732950) (.lf 18663540 23471740)))) (.spC (.spC (.spT (.lf 14757362 18516339) (.lf 18519042 23290779)) (.spT (.lf 14642519 18373348) (.lf 18374925 23110633))) (.spC (.spT (.lf 14414063 18097117) (.lf 18267327 22949376)) (.spT (.lf 14308902 17963705) (.lf 18134054 22780563)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩) (by decide +kernel) c4_B2b_sub_3_p0 c4_B2b_sub_3_p1) c4_B2b_sub_3_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩) (by decide +kernel) c4_B2b_sub_3_p3 c4_B2b_sub_3_p4))

private theorem c4_B2b_sub_4_p0 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 14214126 17828947) (.lf 14214126 17828947)) (.lf 18013942 22613900)) (.spT (.spC (.lf 14117243 17703698) (.lf 14117243 17703698)) (.lf 17891159 22456037))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_4_p1 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 14028125 17586084) (.lf 13945929 17476489)) (.lf 17778218 22308423)) (.spT (.spC (.lf 13801369 17330873) (.spT (.lf 13467106 13467106) (.lf 13841803 17344351))) (.lf 17665752 22161352))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_4_p2 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13402439 13402439) (.lf 13789329 17268596)) (.spT (.lf 13338573 13338573) (.lf 13735464 17201265))) (.lf 17562528 22023718)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_4_p3 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩ ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13275493 13275493) (.lf 13673828 17124580)) (.spT (.lf 13213185 13213185) (.lf 13620571 17058008))) (.lf 17451373 21869811)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_4_p4 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13151634 13151634) (.lf 13580685 17001442)) (.spT (.lf 13090827 13090827) (.lf 13521120 16915405))) (.lf 17349391 21733768)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_4_p5 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13030751 13030751) (.lf 13475024 16854466)) (.spT (.lf 12971392 12971392) (.lf 13422388 16782090))) (.lf 17248031 21598622)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_4_p6 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12912737 12912737) (.lf 13363862 16715733)) (.spT (.lf 12854774 12854774) (.lf 13324787 16657119))) (.lf 17158190 21467937)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_4_p7 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩ ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12797490 12797490) (.lf 13272838 16583933)) (.spT (.lf 12740875 12740875) (.lf 13221042 16519188))) (.lf 17057948 21342634)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_4_p8 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12684915 12684915) (.lf 13169547 16461464)) (.spT (.lf 12629601 12629601) (.lf 13124489 16397096))) (.lf 16958289 21218109)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_4_p9 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12574919 12574919) (.lf 13077813 16337104)) (.spT (.lf 12520861 12520861) (.lf 13026827 16279745))) (.lf 16875727 21102522)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_4_p10 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12467415 12467415) (.lf 12988455 16214117)) (.spT (.lf 12414571 12414571) (.lf 12937769 16150759))) (.lf 16776771 20970599)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_4_p11 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12362318 12362318) (.lf 12899939 16093285)) (.spT (.lf 12310647 12310647) (.lf 12849499 16042845))) (.lf 16695013 20856138)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_4_p12 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12259548 12259548) (.lf 12812953 15979451)) (.spT (.lf 12209012 12209012) (.lf 12763291 15929789))) (.lf 16605555 20742248)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_4_p13 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12159029 12159029) (.lf 12719754 15866260)) (.spT (.lf 12109590 12109590) (.lf 12682670 15816815))) (.lf 16532830 20645281)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_4 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 14214126 17828947) (.lf 14214126 17828947)) (.lf 18013942 22613900)) (.spT (.spC (.lf 14117243 17703698) (.lf 14117243 17703698)) (.lf 17891159 22456037))) (.spC (.spT (.spC (.lf 14028125 17586084) (.lf 13945929 17476489)) (.lf 17778218 22308423)) (.spT (.spC (.lf 13801369 17330873) (.spT (.lf 13467106 13467106) (.lf 13841803 17344351))) (.lf 17665752 22161352)))) (.spC (.spC (.spT (.spC (.spT (.lf 13402439 13402439) (.lf 13789329 17268596)) (.spT (.lf 13338573 13338573) (.lf 13735464 17201265))) (.lf 17562528 22023718)) (.spT (.spC (.spT (.lf 13275493 13275493) (.lf 13673828 17124580)) (.spT (.lf 13213185 13213185) (.lf 13620571 17058008))) (.lf 17451373 21869811))) (.spC (.spT (.spC (.spT (.lf 13151634 13151634) (.lf 13580685 17001442)) (.spT (.lf 13090827 13090827) (.lf 13521120 16915405))) (.lf 17349391 21733768)) (.spT (.spC (.spT (.lf 13030751 13030751) (.lf 13475024 16854466)) (.spT (.lf 12971392 12971392) (.lf 13422388 16782090))) (.lf 17248031 21598622))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12912737 12912737) (.lf 13363862 16715733)) (.spT (.lf 12854774 12854774) (.lf 13324787 16657119))) (.lf 17158190 21467937)) (.spT (.spC (.spT (.lf 12797490 12797490) (.lf 13272838 16583933)) (.spT (.lf 12740875 12740875) (.lf 13221042 16519188))) (.lf 17057948 21342634))) (.spC (.spT (.spC (.spT (.lf 12684915 12684915) (.lf 13169547 16461464)) (.spT (.lf 12629601 12629601) (.lf 13124489 16397096))) (.lf 16958289 21218109)) (.spT (.spC (.spT (.lf 12574919 12574919) (.lf 13077813 16337104)) (.spT (.lf 12520861 12520861) (.lf 13026827 16279745))) (.lf 16875727 21102522)))) (.spC (.spC (.spT (.spC (.spT (.lf 12467415 12467415) (.lf 12988455 16214117)) (.spT (.lf 12414571 12414571) (.lf 12937769 16150759))) (.lf 16776771 20970599)) (.spT (.spC (.spT (.lf 12362318 12362318) (.lf 12899939 16093285)) (.spT (.lf 12310647 12310647) (.lf 12849499 16042845))) (.lf 16695013 20856138))) (.spC (.spT (.spC (.spT (.lf 12259548 12259548) (.lf 12812953 15979451)) (.spT (.lf 12209012 12209012) (.lf 12763291 15929789))) (.lf 16605555 20742248)) (.spT (.spC (.spT (.lf 12159029 12159029) (.lf 12719754 15866260)) (.spT (.lf 12109590 12109590) (.lf 12682670 15816815))) (.lf 16532830 20645281)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩) (by decide +kernel) c4_B2b_sub_4_p0 c4_B2b_sub_4_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩) (by decide +kernel) c4_B2b_sub_4_p2 c4_B2b_sub_4_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩) (by decide +kernel) c4_B2b_sub_4_p4 c4_B2b_sub_4_p5))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩) (by decide +kernel) c4_B2b_sub_4_p6 c4_B2b_sub_4_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩) (by decide +kernel) c4_B2b_sub_4_p8 c4_B2b_sub_4_p9)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩) (by decide +kernel) c4_B2b_sub_4_p10 c4_B2b_sub_4_p11) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩) (by decide +kernel) c4_B2b_sub_4_p12 c4_B2b_sub_4_p13))))

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B2b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 16231933 20514362) (.spC (.spC (.lf 15548337 19630641) (.spC (.lf 15275026 19296595) (.spC (.lf 15125856 19117590) (.spC (.spT (.lf 12822718 12822718) (.lf 15096198 19073103)) (.spT (.lf 12746237 12746237) (.lf 15037343 18992178)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12671116 12671116) (.lf 14968047 18901787)) (.spT (.lf 12597318 12597318) (.lf 14909749 18828914))) (.spC (.spT (.lf 12524809 12524809) (.lf 14837103 18741751)) (.spT (.lf 12453556 12453556) (.lf 14779258 18669445)))) (.spC (.spC (.spT (.lf 12383526 12383526) (.lf 14714475 18590169)) (.spT (.lf 12314688 12314688) (.lf 14657109 18511290))) (.spC (.spT (.lf 12247012 12247012) (.lf 14592833 18439805)) (.spT (.lf 12180469 12180469) (.lf 14535886 18354384))))) (.spC (.spC (.spC (.spT (.lf 12115030 12115030) (.lf 14479564 18291266)) (.spT (.lf 12050668 12050668) (.lf 14423058 18213571))) (.spC (.spT (.lf 11987357 11987357) (.lf 14367046 18143515)) (.spT (.lf 11925072 11925072) (.lf 14311034 18073500)))) (.spC (.spC (.spT (.lf 11863786 11863786) (.lf 14255428 18004013)) (.spT (.lf 11803478 11803478) (.lf 14206799 17941489))) (.spC (.spT (.lf 11744123 11744123) (.lf 14158264 17879046)) (.spT (.lf 11685699 11685699) (.lf 14103066 17810049)))))))) (.spC (.lf 31261769 39701061) (.spC (.lf 30040607 38235665) (.spC (.lf 29571222 37531589) (.spC (.lf 29340197 37242807) (.lf 29340197 37242807)))))) (.spC (.lf 53711111 68669014) (.spC (.lf 52452257 67200350) (.spC (.lf 52042474 66483230) (.spC (.lf 51839183 66229116) (.lf 51839183 66229116)))))) (.spC (.lf 98179076 127336285) (.spC (.lf 97028540 125802237) (.spC (.lf 96649522 125233710) (.lf 96649522 125233710))))) (.spC (.lf 185461448 247421954) (.spC (.lf 184374760 245973037) (.lf 184374760 245973037)))) (.spC (.lf 354027661 499332927) (.lf 354027661 499332927))) (.spC (.lf 667724039 1051482813) (.lf 667724039 1051482813))) (.lf 1218662513 2352639675)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 16730980 21157207) (.lf 16730980 21157207)) (.lf 16698366 21075672)) (.spC (.lf 24208637 30663251) (.lf 24208637 30663251))) (.spT (.lf 18682036 18682036) (.lf 20254537 25610808))) (.spC (.spT (.lf 18466769 18466769) (.lf 20057882 25354849)) (.spT (.lf 18258375 18258375) (.lf 19901790 25140221)))) (.spC (.spC (.spT (.lf 18056529 18056529) (.lf 19707596 24889061)) (.spT (.lf 17860930 17860930) (.lf 19554230 24678182))) (.spC (.spT (.lf 15613065 19694733) (.lf 19402643 24469602)) (.spT (.lf 15476374 19510046) (.lf 19232776 24243112))))) (.spC (.spC (.spC (.spT (.lf 15285042 19271191) (.lf 19087663 24043107)) (.spT (.lf 15166208 19048812) (.lf 18939265 23857610))) (.spC (.spT (.lf 14974575 18883405) (.lf 18791624 23654716)) (.spT (.lf 14872509 18732950) (.lf 18663540 23471740)))) (.spC (.spC (.spT (.lf 14757362 18516339) (.lf 18519042 23290779)) (.spT (.lf 14642519 18373348) (.lf 18374925 23110633))) (.spC (.spT (.lf 14414063 18097117) (.lf 18267327 22949376)) (.spT (.lf 14308902 17963705) (.lf 18134054 22780563)))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 14214126 17828947) (.lf 14214126 17828947)) (.lf 18013942 22613900)) (.spT (.spC (.lf 14117243 17703698) (.lf 14117243 17703698)) (.lf 17891159 22456037))) (.spC (.spT (.spC (.lf 14028125 17586084) (.lf 13945929 17476489)) (.lf 17778218 22308423)) (.spT (.spC (.lf 13801369 17330873) (.spT (.lf 13467106 13467106) (.lf 13841803 17344351))) (.lf 17665752 22161352)))) (.spC (.spC (.spT (.spC (.spT (.lf 13402439 13402439) (.lf 13789329 17268596)) (.spT (.lf 13338573 13338573) (.lf 13735464 17201265))) (.lf 17562528 22023718)) (.spT (.spC (.spT (.lf 13275493 13275493) (.lf 13673828 17124580)) (.spT (.lf 13213185 13213185) (.lf 13620571 17058008))) (.lf 17451373 21869811))) (.spC (.spT (.spC (.spT (.lf 13151634 13151634) (.lf 13580685 17001442)) (.spT (.lf 13090827 13090827) (.lf 13521120 16915405))) (.lf 17349391 21733768)) (.spT (.spC (.spT (.lf 13030751 13030751) (.lf 13475024 16854466)) (.spT (.lf 12971392 12971392) (.lf 13422388 16782090))) (.lf 17248031 21598622))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12912737 12912737) (.lf 13363862 16715733)) (.spT (.lf 12854774 12854774) (.lf 13324787 16657119))) (.lf 17158190 21467937)) (.spT (.spC (.spT (.lf 12797490 12797490) (.lf 13272838 16583933)) (.spT (.lf 12740875 12740875) (.lf 13221042 16519188))) (.lf 17057948 21342634))) (.spC (.spT (.spC (.spT (.lf 12684915 12684915) (.lf 13169547 16461464)) (.spT (.lf 12629601 12629601) (.lf 13124489 16397096))) (.lf 16958289 21218109)) (.spT (.spC (.spT (.lf 12574919 12574919) (.lf 13077813 16337104)) (.spT (.lf 12520861 12520861) (.lf 13026827 16279745))) (.lf 16875727 21102522)))) (.spC (.spC (.spT (.spC (.spT (.lf 12467415 12467415) (.lf 12988455 16214117)) (.spT (.lf 12414571 12414571) (.lf 12937769 16150759))) (.lf 16776771 20970599)) (.spT (.spC (.spT (.lf 12362318 12362318) (.lf 12899939 16093285)) (.spT (.lf 12310647 12310647) (.lf 12849499 16042845))) (.lf 16695013 20856138))) (.spC (.spT (.spC (.spT (.lf 12259548 12259548) (.lf 12812953 15979451)) (.spT (.lf 12209012 12209012) (.lf 12763291 15929789))) (.lf 16605555 20742248)) (.spT (.spC (.spT (.lf 12159029 12159029) (.lf 12719754 15866260)) (.spT (.lf 12109590 12109590) (.lf 12682670 15816815))) (.lf 16532830 20645281)))))) = true) :=
  ⟨c4_B2b_bot_s0_0, c4_B2b_sub_1, c4_B2b_bot_s0_1, c4_B2b_sub_3, c4_B2b_sub_4⟩
