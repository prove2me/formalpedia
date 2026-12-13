-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:16:06.218731+00:00
-- url     : https://prove2.me/submissions/222a4034-69bc-4cf6-a441-fcde671c7843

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
import Definitions.hex_f0.hex_c6.Def_YuHalf_Cert_Data_C4_B9_Base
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

private theorem c4_B9_sub_38_p0 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9518353 15873264) (.lf 11771489 19597837)) (.spT (.lf 9509039 15836595) (.lf 11759971 19557523))) (.lf 16233325 27022795)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_38_p1 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9495117 15802501) (.lf 11742753 19517981)) (.spT (.lf 9476517 15717993) (.lf 11719750 19471976))) (.lf 16209557 26943569)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_38_p2 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9466581 15677367) (.lf 11707463 19427414)) (.spT (.lf 9448200 15639183) (.lf 11684730 19381948))) (.lf 16193759 26880358)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_38_p3 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9438937 15604623) (.lf 11673275 19343719)) (.spT (.lf 9420591 15566513) (.lf 11650586 19298342))) (.lf 16162161 26793465)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_38_p4 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9388667 15536961) (.lf 11639220 19265148)) (.spT (.lf 9370384 15476200) (.lf 11616553 19219815))) (.lf 16146393 26730293)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_38_p5 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9343122 15421532) (.lf 11610870 19185993)) (.spT (.lf 9324909 15383603) (.lf 11588237 19140727))) (.lf 16122764 26651530)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_38_p6 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9315763 15400074) (.lf 11576870 19108290)) (.spT (.lf 9302123 15360303) (.lf 11559920 19063090))) (.lf 16099089 26580551)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_38_p7 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9293048 15331002) (.lf 11548642 19030176)) (.spT (.lf 9274880 15214319) (.lf 11526064 18996309))) (.lf 16083383 26517725)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_38_p8 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9265226 15175015) (.lf 11514067 18953068)) (.spT (.lf 9251693 15146899) (.lf 11497250 18919434))) (.lf 16060059 26447587)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_38_p9 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9238161 15108288) (.lf 11480433 18875305)) (.spT (.lf 9184346 15083962) (.lf 11469233 18847304))) (.lf 16044391 26384913)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_38_p10 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9169795 15051458) (.lf 11451062 18808837)) (.spT (.lf 9160884 15021724) (.lf 11439933 18775452))) (.lf 16028723 26322301)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_38_p11 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9147478 14986822) (.lf 11423192 18735057)) (.spT (.lf 9094001 14912554) (.lf 11412080 18701721))) (.lf 16005266 26259750)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_38_p12 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9085092 14886501) (.lf 11400900 18671956)) (.spT (.lf 9067400 14849468) (.lf 11378698 18627551))) (.lf 15989586 26189277)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_38_p13 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9058553 14780906) (.lf 11367596 18599707)) (.spT (.lf 9049716 14745815) (.lf 11356506 18560891))) (.lf 15973987 26134678)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_38_p14 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9040885 14722301) (.lf 11345424 18533655)) (.spT (.lf 9027641 14694646) (.lf 11328805 18500416))) (.lf 15958398 26072352)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_38_p15 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9020041 14668116) (.lf 11319267 18470682)) (.spT (.lf 9002594 14631683) (.lf 11297373 18426894))) (.lf 15942822 26017833)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_38 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9518353 15873264) (.lf 11771489 19597837)) (.spT (.lf 9509039 15836595) (.lf 11759971 19557523))) (.lf 16233325 27022795)) (.spT (.spC (.spT (.lf 9495117 15802501) (.lf 11742753 19517981)) (.spT (.lf 9476517 15717993) (.lf 11719750 19471976))) (.lf 16209557 26943569))) (.spC (.spT (.spC (.spT (.lf 9466581 15677367) (.lf 11707463 19427414)) (.spT (.lf 9448200 15639183) (.lf 11684730 19381948))) (.lf 16193759 26880358)) (.spT (.spC (.spT (.lf 9438937 15604623) (.lf 11673275 19343719)) (.spT (.lf 9420591 15566513) (.lf 11650586 19298342))) (.lf 16162161 26793465)))) (.spC (.spC (.spT (.spC (.spT (.lf 9388667 15536961) (.lf 11639220 19265148)) (.spT (.lf 9370384 15476200) (.lf 11616553 19219815))) (.lf 16146393 26730293)) (.spT (.spC (.spT (.lf 9343122 15421532) (.lf 11610870 19185993)) (.spT (.lf 9324909 15383603) (.lf 11588237 19140727))) (.lf 16122764 26651530))) (.spC (.spT (.spC (.spT (.lf 9315763 15400074) (.lf 11576870 19108290)) (.spT (.lf 9302123 15360303) (.lf 11559920 19063090))) (.lf 16099089 26580551)) (.spT (.spC (.spT (.lf 9293048 15331002) (.lf 11548642 19030176)) (.spT (.lf 9274880 15214319) (.lf 11526064 18996309))) (.lf 16083383 26517725))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9265226 15175015) (.lf 11514067 18953068)) (.spT (.lf 9251693 15146899) (.lf 11497250 18919434))) (.lf 16060059 26447587)) (.spT (.spC (.spT (.lf 9238161 15108288) (.lf 11480433 18875305)) (.spT (.lf 9184346 15083962) (.lf 11469233 18847304))) (.lf 16044391 26384913))) (.spC (.spT (.spC (.spT (.lf 9169795 15051458) (.lf 11451062 18808837)) (.spT (.lf 9160884 15021724) (.lf 11439933 18775452))) (.lf 16028723 26322301)) (.spT (.spC (.spT (.lf 9147478 14986822) (.lf 11423192 18735057)) (.spT (.lf 9094001 14912554) (.lf 11412080 18701721))) (.lf 16005266 26259750)))) (.spC (.spC (.spT (.spC (.spT (.lf 9085092 14886501) (.lf 11400900 18671956)) (.spT (.lf 9067400 14849468) (.lf 11378698 18627551))) (.lf 15989586 26189277)) (.spT (.spC (.spT (.lf 9058553 14780906) (.lf 11367596 18599707)) (.spT (.lf 9049716 14745815) (.lf 11356506 18560891))) (.lf 15973987 26134678))) (.spC (.spT (.spC (.spT (.lf 9040885 14722301) (.lf 11345424 18533655)) (.spT (.lf 9027641 14694646) (.lf 11328805 18500416))) (.lf 15958398 26072352)) (.spT (.spC (.spT (.lf 9020041 14668116) (.lf 11319267 18470682)) (.spT (.lf 9002594 14631683) (.lf 11297373 18426894))) (.lf 15942822 26017833)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) c4_B9_sub_38_p0 c4_B9_sub_38_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) c4_B9_sub_38_p2 c4_B9_sub_38_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) c4_B9_sub_38_p4 c4_B9_sub_38_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) c4_B9_sub_38_p6 c4_B9_sub_38_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) c4_B9_sub_38_p8 c4_B9_sub_38_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) c4_B9_sub_38_p10 c4_B9_sub_38_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) c4_B9_sub_38_p12 c4_B9_sub_38_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) c4_B9_sub_38_p14 c4_B9_sub_38_p15))))

private theorem c4_B9_sub_39_p0 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 34226147 61724905) (.lf 34226147 61724905)) (.spC (.lf 34059353 60924294) (.lf 34059353 60924294))) (.spC (.spC (.lf 33960313 60262688) (.lf 33960313 60262688)) (.spC (.lf 33861014 59666893) (.lf 33861014 59666893)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_39_p1 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 33828268 59157697) (.lf 33828268 59157697)) (.spC (.lf 33795265 58712154) (.lf 33795265 58712154))) (.spC (.spC (.lf 33795265 58315373) (.lf 33795265 58315373)) (.spC (.lf 33828268 57985342) (.lf 33828268 57985342)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_39_p2 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 33859984 57659200) (.lf 33859984 57659200)) (.spC (.lf 33909632 57410960) (.lf 33909632 57410960))) (.spC (.spC (.lf 33959378 57162104) (.lf 33959378 57162104)) (.spC (.lf 34025769 56962929) (.lf 34025769 56962929)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_39_p3 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 34125553 56796298) (.lf 34125553 56796298)) (.spC (.lf 34225628 56629506) (.lf 34225628 56629506))) (.spC (.spC (.lf 34292344 56479100) (.lf 34292344 56479100)) (.spC (.lf 34393007 56361661) (.lf 34393007 56361661)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_39 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 34226147 61724905) (.lf 34226147 61724905)) (.spC (.lf 34059353 60924294) (.lf 34059353 60924294))) (.spC (.spC (.lf 33960313 60262688) (.lf 33960313 60262688)) (.spC (.lf 33861014 59666893) (.lf 33861014 59666893)))) (.spC (.spC (.spC (.lf 33828268 59157697) (.lf 33828268 59157697)) (.spC (.lf 33795265 58712154) (.lf 33795265 58712154))) (.spC (.spC (.lf 33795265 58315373) (.lf 33795265 58315373)) (.spC (.lf 33828268 57985342) (.lf 33828268 57985342))))) (.spC (.spC (.spC (.spC (.lf 33859984 57659200) (.lf 33859984 57659200)) (.spC (.lf 33909632 57410960) (.lf 33909632 57410960))) (.spC (.spC (.lf 33959378 57162104) (.lf 33959378 57162104)) (.spC (.lf 34025769 56962929) (.lf 34025769 56962929)))) (.spC (.spC (.spC (.lf 34125553 56796298) (.lf 34125553 56796298)) (.spC (.lf 34225628 56629506) (.lf 34225628 56629506))) (.spC (.spC (.lf 34292344 56479100) (.lf 34292344 56479100)) (.spC (.lf 34393007 56361661) (.lf 34393007 56361661)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B9_sub_39_p0 c4_B9_sub_39_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B9_sub_39_p2 c4_B9_sub_39_p3))

private theorem c4_B9_sub_40_p0 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 57501005 104020291) (.lf 57501005 104020291)) (.spC (.lf 57669630 103458209) (.lf 57669630 103458209))) (.spC (.spC (.lf 57838695 103006339) (.lf 57838695 103006339)) (.spC (.lf 58121941 102666444) (.lf 58121941 102666444)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_40_p1 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 58348789 102381013) (.lf 58348789 102381013)) (.spC (.lf 58634392 102152530) (.lf 58634392 102152530))) (.spC (.spC (.lf 58920878 101980243) (.lf 58920878 101980243)) (.spC (.lf 59209423 101864825) (.lf 59209423 101864825)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_40_p2 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 59554608 101766887) (.lf 59554608 101766887)) (.spC (.lf 59846256 101679392) (.lf 59846256 101679392))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_40_p3 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 60198125 101679048) (.lf 60198125 101679048)) (.spC (.spT (.lf 51488182 86533772) (.lf 60463186 101649568)) (.spT (.lf 51639247 86518989) (.lf 60640584 101679135)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_40_p4 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51788825 86474237) (.lf 60816235 101678296)) (.spT (.lf 51940773 86429629) (.lf 60994669 101678296))) (.spC (.spT (.lf 52093167 86414628) (.lf 61173627 101708035)) (.spT (.lf 52246008 86878993) (.lf 61353110 101737949)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_40_p5 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52399302 86625209) (.lf 61533126 101768127)) (.spT (.lf 52527418 86618275) (.lf 61683574 101798216))) (.spC (.spT (.lf 52707232 86626754) (.lf 61894731 101858661)) (.spT (.lf 52861874 86612331) (.lf 62076329 101888927)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_40 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 57501005 104020291) (.lf 57501005 104020291)) (.spC (.lf 57669630 103458209) (.lf 57669630 103458209))) (.spC (.spC (.lf 57838695 103006339) (.lf 57838695 103006339)) (.spC (.lf 58121941 102666444) (.lf 58121941 102666444)))) (.spC (.spC (.spC (.lf 58348789 102381013) (.lf 58348789 102381013)) (.spC (.lf 58634392 102152530) (.lf 58634392 102152530))) (.spC (.spC (.lf 58920878 101980243) (.lf 58920878 101980243)) (.spC (.lf 59209423 101864825) (.lf 59209423 101864825))))) (.spC (.spC (.spC (.spC (.lf 59554608 101766887) (.lf 59554608 101766887)) (.spC (.lf 59846256 101679392) (.lf 59846256 101679392))) (.spC (.spC (.lf 60198125 101679048) (.lf 60198125 101679048)) (.spC (.spT (.lf 51488182 86533772) (.lf 60463186 101649568)) (.spT (.lf 51639247 86518989) (.lf 60640584 101679135))))) (.spC (.spC (.spC (.spT (.lf 51788825 86474237) (.lf 60816235 101678296)) (.spT (.lf 51940773 86429629) (.lf 60994669 101678296))) (.spC (.spT (.lf 52093167 86414628) (.lf 61173627 101708035)) (.spT (.lf 52246008 86878993) (.lf 61353110 101737949)))) (.spC (.spC (.spT (.lf 52399302 86625209) (.lf 61533126 101768127)) (.spT (.lf 52527418 86618275) (.lf 61683574 101798216))) (.spC (.spT (.lf 52707232 86626754) (.lf 61894731 101858661)) (.spT (.lf 52861874 86612331) (.lf 62076329 101888927))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B9_sub_40_p0 c4_B9_sub_40_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) c4_B9_sub_40_p2 c4_B9_sub_40_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B9_sub_40_p4 c4_B9_sub_40_p5)))

private theorem c4_B9_sub_41_p0 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.lf 103794045 188996936) (.spT (.lf 89080349 160291396) (.lf 104608116 188895177))) (.spC (.spT (.lf 89777671 160478408) (.lf 105426990 188894277)) (.spT (.lf 90525818 159929713) (.lf 106305548 188997637)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_41_p1 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 91284508 160729927) (.lf 107196487 189203994)) (.spT (.lf 92000465 160716790) (.lf 108037243 189414183))) (.spC (.spT (.lf 92722059 160703550) (.lf 108884620 189626027)) (.spT (.lf 93449291 160796956) (.lf 109738617 189946276)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_41_p2 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 93798836 160864273) (.lf 110656692 190257457)) (.spT (.lf 94580877 160944830) (.lf 111579283 190583077))) (.spC (.spT (.lf 94836924 161109036) (.lf 112399317 190965104)) (.spT (.lf 95581107 161260629) (.lf 113281313 191350977)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_41_p3 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 96328618 161467265) (.lf 114167251 191792940)) (.spT (.lf 97084136 162126594) (.lf 115062680 192240655))) (.spC (.spT (.lf 97846138 162341996) (.lf 115965794 192692419)) (.spT (.lf 98565243 163029806) (.lf 116818065 193146964)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_41 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 103794045 188996936) (.spT (.lf 89080349 160291396) (.lf 104608116 188895177))) (.spC (.spT (.lf 89777671 160478408) (.lf 105426990 188894277)) (.spT (.lf 90525818 159929713) (.lf 106305548 188997637)))) (.spC (.spC (.spT (.lf 91284508 160729927) (.lf 107196487 189203994)) (.spT (.lf 92000465 160716790) (.lf 108037243 189414183))) (.spC (.spT (.lf 92722059 160703550) (.lf 108884620 189626027)) (.spT (.lf 93449291 160796956) (.lf 109738617 189946276))))) (.spC (.spC (.spC (.spT (.lf 93798836 160864273) (.lf 110656692 190257457)) (.spT (.lf 94580877 160944830) (.lf 111579283 190583077))) (.spC (.spT (.lf 94836924 161109036) (.lf 112399317 190965104)) (.spT (.lf 95581107 161260629) (.lf 113281313 191350977)))) (.spC (.spC (.spT (.lf 96328618 161467265) (.lf 114167251 191792940)) (.spT (.lf 97084136 162126594) (.lf 115062680 192240655))) (.spC (.spT (.lf 97846138 162341996) (.lf 115965794 192692419)) (.spT (.lf 98565243 163029806) (.lf 116818065 193146964)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B9_sub_41_p0 c4_B9_sub_41_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B9_sub_41_p2 c4_B9_sub_41_p3))

private theorem c4_B9_sub_42_p0 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 165803179 303866963) (.lf 196507471 360669904)) (.spT (.lf 169240362 304629266) (.lf 200581170 362609761))) (.spC (.spT (.lf 172749276 306213131) (.lf 204739882 364595988)) (.spT (.lf 175507087 307838664) (.lf 208975880 366613130)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_42_p1 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 178904560 309106797) (.lf 212526995 368880014)) (.spT (.lf 182009970 310442950) (.lf 216718848 371395126))) (.spC (.spT (.lf 185047671 312627055) (.lf 220335831 373735821)) (.spT (.lf 189208506 314808480) (.lf 224247118 376126052)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_42 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 165803179 303866963) (.lf 196507471 360669904)) (.spT (.lf 169240362 304629266) (.lf 200581170 362609761))) (.spC (.spT (.lf 172749276 306213131) (.lf 204739882 364595988)) (.spT (.lf 175507087 307838664) (.lf 208975880 366613130)))) (.spC (.spC (.spT (.lf 178904560 309106797) (.lf 212526995 368880014)) (.spT (.lf 182009970 310442950) (.lf 216718848 371395126))) (.spC (.spT (.lf 185047671 312627055) (.lf 220335831 373735821)) (.spT (.lf 189208506 314808480) (.lf 224247118 376126052))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B9_sub_42_p0 c4_B9_sub_42_p1)

theorem c4_B9_sub_43 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 322305594 595024294) (.lf 381991815 711412425)) (.spT (.lf 336487040 603714608) (.lf 398799455 722108196))) (.spC (.spT (.lf 350600357 612361686) (.lf 415526349 732474771)) (.spT (.lf 361465457 619657792) (.lf 430396079 742387924)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9518353 15873264) (.lf 11771489 19597837)) (.spT (.lf 9509039 15836595) (.lf 11759971 19557523))) (.lf 16233325 27022795)) (.spT (.spC (.spT (.lf 9495117 15802501) (.lf 11742753 19517981)) (.spT (.lf 9476517 15717993) (.lf 11719750 19471976))) (.lf 16209557 26943569))) (.spC (.spT (.spC (.spT (.lf 9466581 15677367) (.lf 11707463 19427414)) (.spT (.lf 9448200 15639183) (.lf 11684730 19381948))) (.lf 16193759 26880358)) (.spT (.spC (.spT (.lf 9438937 15604623) (.lf 11673275 19343719)) (.spT (.lf 9420591 15566513) (.lf 11650586 19298342))) (.lf 16162161 26793465)))) (.spC (.spC (.spT (.spC (.spT (.lf 9388667 15536961) (.lf 11639220 19265148)) (.spT (.lf 9370384 15476200) (.lf 11616553 19219815))) (.lf 16146393 26730293)) (.spT (.spC (.spT (.lf 9343122 15421532) (.lf 11610870 19185993)) (.spT (.lf 9324909 15383603) (.lf 11588237 19140727))) (.lf 16122764 26651530))) (.spC (.spT (.spC (.spT (.lf 9315763 15400074) (.lf 11576870 19108290)) (.spT (.lf 9302123 15360303) (.lf 11559920 19063090))) (.lf 16099089 26580551)) (.spT (.spC (.spT (.lf 9293048 15331002) (.lf 11548642 19030176)) (.spT (.lf 9274880 15214319) (.lf 11526064 18996309))) (.lf 16083383 26517725))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9265226 15175015) (.lf 11514067 18953068)) (.spT (.lf 9251693 15146899) (.lf 11497250 18919434))) (.lf 16060059 26447587)) (.spT (.spC (.spT (.lf 9238161 15108288) (.lf 11480433 18875305)) (.spT (.lf 9184346 15083962) (.lf 11469233 18847304))) (.lf 16044391 26384913))) (.spC (.spT (.spC (.spT (.lf 9169795 15051458) (.lf 11451062 18808837)) (.spT (.lf 9160884 15021724) (.lf 11439933 18775452))) (.lf 16028723 26322301)) (.spT (.spC (.spT (.lf 9147478 14986822) (.lf 11423192 18735057)) (.spT (.lf 9094001 14912554) (.lf 11412080 18701721))) (.lf 16005266 26259750)))) (.spC (.spC (.spT (.spC (.spT (.lf 9085092 14886501) (.lf 11400900 18671956)) (.spT (.lf 9067400 14849468) (.lf 11378698 18627551))) (.lf 15989586 26189277)) (.spT (.spC (.spT (.lf 9058553 14780906) (.lf 11367596 18599707)) (.spT (.lf 9049716 14745815) (.lf 11356506 18560891))) (.lf 15973987 26134678))) (.spC (.spT (.spC (.spT (.lf 9040885 14722301) (.lf 11345424 18533655)) (.spT (.lf 9027641 14694646) (.lf 11328805 18500416))) (.lf 15958398 26072352)) (.spT (.spC (.spT (.lf 9020041 14668116) (.lf 11319267 18470682)) (.spT (.lf 9002594 14631683) (.lf 11297373 18426894))) (.lf 15942822 26017833)))))) = true) ∧
    (evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 34226147 61724905) (.lf 34226147 61724905)) (.spC (.lf 34059353 60924294) (.lf 34059353 60924294))) (.spC (.spC (.lf 33960313 60262688) (.lf 33960313 60262688)) (.spC (.lf 33861014 59666893) (.lf 33861014 59666893)))) (.spC (.spC (.spC (.lf 33828268 59157697) (.lf 33828268 59157697)) (.spC (.lf 33795265 58712154) (.lf 33795265 58712154))) (.spC (.spC (.lf 33795265 58315373) (.lf 33795265 58315373)) (.spC (.lf 33828268 57985342) (.lf 33828268 57985342))))) (.spC (.spC (.spC (.spC (.lf 33859984 57659200) (.lf 33859984 57659200)) (.spC (.lf 33909632 57410960) (.lf 33909632 57410960))) (.spC (.spC (.lf 33959378 57162104) (.lf 33959378 57162104)) (.spC (.lf 34025769 56962929) (.lf 34025769 56962929)))) (.spC (.spC (.spC (.lf 34125553 56796298) (.lf 34125553 56796298)) (.spC (.lf 34225628 56629506) (.lf 34225628 56629506))) (.spC (.spC (.lf 34292344 56479100) (.lf 34292344 56479100)) (.spC (.lf 34393007 56361661) (.lf 34393007 56361661)))))) = true) ∧
    (evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 57501005 104020291) (.lf 57501005 104020291)) (.spC (.lf 57669630 103458209) (.lf 57669630 103458209))) (.spC (.spC (.lf 57838695 103006339) (.lf 57838695 103006339)) (.spC (.lf 58121941 102666444) (.lf 58121941 102666444)))) (.spC (.spC (.spC (.lf 58348789 102381013) (.lf 58348789 102381013)) (.spC (.lf 58634392 102152530) (.lf 58634392 102152530))) (.spC (.spC (.lf 58920878 101980243) (.lf 58920878 101980243)) (.spC (.lf 59209423 101864825) (.lf 59209423 101864825))))) (.spC (.spC (.spC (.spC (.lf 59554608 101766887) (.lf 59554608 101766887)) (.spC (.lf 59846256 101679392) (.lf 59846256 101679392))) (.spC (.spC (.lf 60198125 101679048) (.lf 60198125 101679048)) (.spC (.spT (.lf 51488182 86533772) (.lf 60463186 101649568)) (.spT (.lf 51639247 86518989) (.lf 60640584 101679135))))) (.spC (.spC (.spC (.spT (.lf 51788825 86474237) (.lf 60816235 101678296)) (.spT (.lf 51940773 86429629) (.lf 60994669 101678296))) (.spC (.spT (.lf 52093167 86414628) (.lf 61173627 101708035)) (.spT (.lf 52246008 86878993) (.lf 61353110 101737949)))) (.spC (.spC (.spT (.lf 52399302 86625209) (.lf 61533126 101768127)) (.spT (.lf 52527418 86618275) (.lf 61683574 101798216))) (.spC (.spT (.lf 52707232 86626754) (.lf 61894731 101858661)) (.spT (.lf 52861874 86612331) (.lf 62076329 101888927))))))) = true) ∧
    (evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 103794045 188996936) (.spT (.lf 89080349 160291396) (.lf 104608116 188895177))) (.spC (.spT (.lf 89777671 160478408) (.lf 105426990 188894277)) (.spT (.lf 90525818 159929713) (.lf 106305548 188997637)))) (.spC (.spC (.spT (.lf 91284508 160729927) (.lf 107196487 189203994)) (.spT (.lf 92000465 160716790) (.lf 108037243 189414183))) (.spC (.spT (.lf 92722059 160703550) (.lf 108884620 189626027)) (.spT (.lf 93449291 160796956) (.lf 109738617 189946276))))) (.spC (.spC (.spC (.spT (.lf 93798836 160864273) (.lf 110656692 190257457)) (.spT (.lf 94580877 160944830) (.lf 111579283 190583077))) (.spC (.spT (.lf 94836924 161109036) (.lf 112399317 190965104)) (.spT (.lf 95581107 161260629) (.lf 113281313 191350977)))) (.spC (.spC (.spT (.lf 96328618 161467265) (.lf 114167251 191792940)) (.spT (.lf 97084136 162126594) (.lf 115062680 192240655))) (.spC (.spT (.lf 97846138 162341996) (.lf 115965794 192692419)) (.spT (.lf 98565243 163029806) (.lf 116818065 193146964)))))) = true) ∧
    (evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 165803179 303866963) (.lf 196507471 360669904)) (.spT (.lf 169240362 304629266) (.lf 200581170 362609761))) (.spC (.spT (.lf 172749276 306213131) (.lf 204739882 364595988)) (.spT (.lf 175507087 307838664) (.lf 208975880 366613130)))) (.spC (.spC (.spT (.lf 178904560 309106797) (.lf 212526995 368880014)) (.spT (.lf 182009970 310442950) (.lf 216718848 371395126))) (.spC (.spT (.lf 185047671 312627055) (.lf 220335831 373735821)) (.spT (.lf 189208506 314808480) (.lf 224247118 376126052))))) = true) ∧
    (evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 322305594 595024294) (.lf 381991815 711412425)) (.spT (.lf 336487040 603714608) (.lf 398799455 722108196))) (.spC (.spT (.lf 350600357 612361686) (.lf 415526349 732474771)) (.spT (.lf 361465457 619657792) (.lf 430396079 742387924)))) = true) :=
  ⟨c4_B9_sub_38, c4_B9_sub_39, c4_B9_sub_40, c4_B9_sub_41, c4_B9_sub_42, c4_B9_sub_43⟩
