-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P01_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:46:02.584158+00:00
-- url     : https://prove2.me/submissions/875b6ebd-e987-425d-9896-f1cdd113636f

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

private theorem c4_B5_sub_27_p0 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11273046 15856744) (.lf 13422790 18897845)) (.spT (.lf 11240148 15806861) (.lf 13383618 18839087))) (.lf 17735045 24974681)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_27_p1 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11155123 15705853) (.lf 13344447 18781331)) (.spT (.lf 11127942 15713321) (.lf 13311931 18729306))) (.lf 17665902 24870967)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_27_p2 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11107972 15659157) (.lf 13288041 18669729)) (.spT (.lf 11075618 15512811) (.lf 13249338 18618125))) (.lf 17614180 24784808)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_27_p3 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11054018 15472564) (.lf 13223498 18571822)) (.spT (.lf 11021759 15430156) (.lf 13184908 18520369))) (.lf 17562727 24681901)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_27_p4 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10989279 15385604) (.lf 13146053 18466711)) (.spT (.lf 10967857 15340359) (.lf 13120427 18415459))) (.lf 17493903 24578472)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_27_p5 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10941096 15295435) (.lf 13088414 18363032)) (.spT (.lf 10914397 15251819) (.lf 13056475 18311931))) (.lf 17442701 24476069)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_27_p6 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10893080 15209820) (.lf 13030974 18263954)) (.spT (.lf 10861135 15167824) (.lf 12992760 18213002))) (.lf 17391616 24390932)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_27_p7 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10738686 15024804) (.lf 12967470 18165363)) (.spT (.lf 10707133 14976878) (.lf 12929368 18108210))) (.lf 17340763 24306178)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_27_p8 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10689716 14994888) (.lf 12908336 18070702)) (.spT (.lf 10663783 14952244) (.lf 12877020 18020597))) (.lf 17282581 24206472)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_27_p9 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10637786 14890443) (.lf 12845628 17976404)) (.spT (.lf 10617090 14846464) (.lf 12820637 17926421))) (.lf 17240449 24122208)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_27_p10 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10596273 14786401) (.lf 12795499 17885311)) (.spT (.lf 10545548 14744108) (.lf 12764351 17835474))) (.lf 17189890 24038009)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_27_p11 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10519845 14704641) (.lf 12733240 17788473)) (.spT (.lf 10524139 14667179) (.lf 12708394 17744993))) (.lf 17139627 23954238)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_27_p12 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10445309 14586263) (.lf 12672982 17705005)) (.spT (.lf 10425106 14543271) (.lf 12648469 17655980))) (.lf 17089933 23871212)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_27_p13 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10408469 14506984) (.lf 12628285 17614726)) (.spT (.lf 10383021 14471356) (.lf 12597409 17571500))) (.lf 17039913 23787847)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_27_p14 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10364258 14430959) (.lf 12574645 17525501)) (.spT (.lf 10344153 14400372) (.lf 12550252 17488911))) (.lf 17006665 23721349)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_27_p15 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10323930 14353916) (.lf 12525716 17436417)) (.spT (.lf 10269467 14302019) (.lf 12489234 17399934))) (.lf 16956937 23638471)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_27 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11273046 15856744) (.lf 13422790 18897845)) (.spT (.lf 11240148 15806861) (.lf 13383618 18839087))) (.lf 17735045 24974681)) (.spT (.spC (.spT (.lf 11155123 15705853) (.lf 13344447 18781331)) (.spT (.lf 11127942 15713321) (.lf 13311931 18729306))) (.lf 17665902 24870967))) (.spC (.spT (.spC (.spT (.lf 11107972 15659157) (.lf 13288041 18669729)) (.spT (.lf 11075618 15512811) (.lf 13249338 18618125))) (.lf 17614180 24784808)) (.spT (.spC (.spT (.lf 11054018 15472564) (.lf 13223498 18571822)) (.spT (.lf 11021759 15430156) (.lf 13184908 18520369))) (.lf 17562727 24681901)))) (.spC (.spC (.spT (.spC (.spT (.lf 10989279 15385604) (.lf 13146053 18466711)) (.spT (.lf 10967857 15340359) (.lf 13120427 18415459))) (.lf 17493903 24578472)) (.spT (.spC (.spT (.lf 10941096 15295435) (.lf 13088414 18363032)) (.spT (.lf 10914397 15251819) (.lf 13056475 18311931))) (.lf 17442701 24476069))) (.spC (.spT (.spC (.spT (.lf 10893080 15209820) (.lf 13030974 18263954)) (.spT (.lf 10861135 15167824) (.lf 12992760 18213002))) (.lf 17391616 24390932)) (.spT (.spC (.spT (.lf 10738686 15024804) (.lf 12967470 18165363)) (.spT (.lf 10707133 14976878) (.lf 12929368 18108210))) (.lf 17340763 24306178))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10689716 14994888) (.lf 12908336 18070702)) (.spT (.lf 10663783 14952244) (.lf 12877020 18020597))) (.lf 17282581 24206472)) (.spT (.spC (.spT (.lf 10637786 14890443) (.lf 12845628 17976404)) (.spT (.lf 10617090 14846464) (.lf 12820637 17926421))) (.lf 17240449 24122208))) (.spC (.spT (.spC (.spT (.lf 10596273 14786401) (.lf 12795499 17885311)) (.spT (.lf 10545548 14744108) (.lf 12764351 17835474))) (.lf 17189890 24038009)) (.spT (.spC (.spT (.lf 10519845 14704641) (.lf 12733240 17788473)) (.spT (.lf 10524139 14667179) (.lf 12708394 17744993))) (.lf 17139627 23954238)))) (.spC (.spC (.spT (.spC (.spT (.lf 10445309 14586263) (.lf 12672982 17705005)) (.spT (.lf 10425106 14543271) (.lf 12648469 17655980))) (.lf 17089933 23871212)) (.spT (.spC (.spT (.lf 10408469 14506984) (.lf 12628285 17614726)) (.spT (.lf 10383021 14471356) (.lf 12597409 17571500))) (.lf 17039913 23787847))) (.spC (.spT (.spC (.spT (.lf 10364258 14430959) (.lf 12574645 17525501)) (.spT (.lf 10344153 14400372) (.lf 12550252 17488911))) (.lf 17006665 23721349)) (.spT (.spC (.spT (.lf 10323930 14353916) (.lf 12525716 17436417)) (.spT (.lf 10269467 14302019) (.lf 12489234 17399934))) (.lf 16956937 23638471)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩) (by decide +kernel) c4_B5_sub_27_p0 c4_B5_sub_27_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩) (by decide +kernel) c4_B5_sub_27_p2 c4_B5_sub_27_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩) (by decide +kernel) c4_B5_sub_27_p4 c4_B5_sub_27_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩) (by decide +kernel) c4_B5_sub_27_p6 c4_B5_sub_27_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩) (by decide +kernel) c4_B5_sub_27_p8 c4_B5_sub_27_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩) (by decide +kernel) c4_B5_sub_27_p10 c4_B5_sub_27_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩) (by decide +kernel) c4_B5_sub_27_p12 c4_B5_sub_27_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩) (by decide +kernel) c4_B5_sub_27_p14 c4_B5_sub_27_p15))))

private theorem c4_B5_sub_28_p0 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10250442 14269708) (.lf 12466095 17361884)) (.spT (.lf 10211172 14207465) (.lf 12447905 17319441))) (.lf 16909057 23558552)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_28_p1 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10186284 14179392) (.lf 12417565 17283783)) (.spT (.lf 10166428 14137032) (.lf 12393360 17235371))) (.lf 16876064 23492566)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_28_p2 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10134531 14079128) (.lf 12369201 17195586)) (.spT (.lf 10102700 14049006) (.lf 12345066 17159384))) (.lf 16826735 23410356)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_28_p3 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10082988 14014932) (.lf 12320978 17119241)) (.spT (.lf 10049091 13969838) (.lf 12308934 17095153))) (.lf 16793902 23344690)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_28_p4 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10019573 13939213) (.lf 12272778 17055348)) (.spT (.lf 9999965 13897277) (.lf 12248761 17007314))) (.lf 16744572 23262511)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_28_p5 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9980453 13838314) (.lf 12224861 16966159)) (.spT (.lf 9960883 13832322) (.lf 12200891 16930204))) (.lf 16711900 23197167)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_28_p6 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9946788 13798682) (.lf 12183626 16892181)) (.spT (.lf 9927474 13721703) (.lf 12159969 16856695))) (.lf 16671179 23132045)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_28_p7 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9889217 13697119) (.lf 12142156 16827518)) (.spT (.lf 9865179 13657505) (.lf 12112642 16780296))) (.lf 16638666 23067018)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_28_p8 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9827066 13612473) (.lf 12094850 16754299)) (.spT (.lf 9817497 13580202) (.lf 12083073 16718969))) (.lf 16598049 23002121)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_28_p9 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9788791 13525089) (.lf 12047743 16678209)) (.spT (.lf 9774466 13494442) (.lf 12030112 16642948))) (.lf 16565662 22937348)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_28_p10 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9755436 13474698) (.lf 12006690 16617074)) (.spT (.lf 9745909 13442591) (.lf 11994965 16581898))) (.lf 16525337 22872828)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_28_p11 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9722127 13411198) (.lf 11965694 16542844)) (.spT (.lf 9679776 13370585) (.lf 11942278 16519428))) (.lf 16501142 22824437)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_28_p12 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9646109 13336269) (.lf 11929488 16481739)) (.spT (.lf 9632096 13282910) (.lf 11912157 16447077))) (.lf 16460910 22760073)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_28_p13 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9613301 13260228) (.lf 11888914 16418220)) (.spT (.lf 9603977 13228696) (.lf 11877382 16383626))) (.lf 16428791 22695836)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_28_p14 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9575932 13205652) (.lf 11842698 16351369)) (.spT (.lf 9566626 13174182) (.lf 11831189 16316842))) (.lf 21008317 28916628)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_28_p15 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9547959 13148149) (.lf 11808104 16284677)) (.spT (.lf 9529383 13119792) (.lf 11785131 16250218))) (.lf 20967325 28848392)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_28 :
    evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10250442 14269708) (.lf 12466095 17361884)) (.spT (.lf 10211172 14207465) (.lf 12447905 17319441))) (.lf 16909057 23558552)) (.spT (.spC (.spT (.lf 10186284 14179392) (.lf 12417565 17283783)) (.spT (.lf 10166428 14137032) (.lf 12393360 17235371))) (.lf 16876064 23492566))) (.spC (.spT (.spC (.spT (.lf 10134531 14079128) (.lf 12369201 17195586)) (.spT (.lf 10102700 14049006) (.lf 12345066 17159384))) (.lf 16826735 23410356)) (.spT (.spC (.spT (.lf 10082988 14014932) (.lf 12320978 17119241)) (.spT (.lf 10049091 13969838) (.lf 12308934 17095153))) (.lf 16793902 23344690)))) (.spC (.spC (.spT (.spC (.spT (.lf 10019573 13939213) (.lf 12272778 17055348)) (.spT (.lf 9999965 13897277) (.lf 12248761 17007314))) (.lf 16744572 23262511)) (.spT (.spC (.spT (.lf 9980453 13838314) (.lf 12224861 16966159)) (.spT (.lf 9960883 13832322) (.lf 12200891 16930204))) (.lf 16711900 23197167))) (.spC (.spT (.spC (.spT (.lf 9946788 13798682) (.lf 12183626 16892181)) (.spT (.lf 9927474 13721703) (.lf 12159969 16856695))) (.lf 16671179 23132045)) (.spT (.spC (.spT (.lf 9889217 13697119) (.lf 12142156 16827518)) (.spT (.lf 9865179 13657505) (.lf 12112642 16780296))) (.lf 16638666 23067018))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9827066 13612473) (.lf 12094850 16754299)) (.spT (.lf 9817497 13580202) (.lf 12083073 16718969))) (.lf 16598049 23002121)) (.spT (.spC (.spT (.lf 9788791 13525089) (.lf 12047743 16678209)) (.spT (.lf 9774466 13494442) (.lf 12030112 16642948))) (.lf 16565662 22937348))) (.spC (.spT (.spC (.spT (.lf 9755436 13474698) (.lf 12006690 16617074)) (.spT (.lf 9745909 13442591) (.lf 11994965 16581898))) (.lf 16525337 22872828)) (.spT (.spC (.spT (.lf 9722127 13411198) (.lf 11965694 16542844)) (.spT (.lf 9679776 13370585) (.lf 11942278 16519428))) (.lf 16501142 22824437)))) (.spC (.spC (.spT (.spC (.spT (.lf 9646109 13336269) (.lf 11929488 16481739)) (.spT (.lf 9632096 13282910) (.lf 11912157 16447077))) (.lf 16460910 22760073)) (.spT (.spC (.spT (.lf 9613301 13260228) (.lf 11888914 16418220)) (.spT (.lf 9603977 13228696) (.lf 11877382 16383626))) (.lf 16428791 22695836))) (.spC (.spT (.spC (.spT (.lf 9575932 13205652) (.lf 11842698 16351369)) (.spT (.lf 9566626 13174182) (.lf 11831189 16316842))) (.lf 21008317 28916628)) (.spT (.spC (.spT (.lf 9547959 13148149) (.lf 11808104 16284677)) (.spT (.lf 9529383 13119792) (.lf 11785131 16250218))) (.lf 20967325 28848392)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩) (by decide +kernel) c4_B5_sub_28_p0 c4_B5_sub_28_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩) (by decide +kernel) c4_B5_sub_28_p2 c4_B5_sub_28_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) c4_B5_sub_28_p4 c4_B5_sub_28_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) c4_B5_sub_28_p6 c4_B5_sub_28_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) c4_B5_sub_28_p8 c4_B5_sub_28_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) c4_B5_sub_28_p10 c4_B5_sub_28_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) c4_B5_sub_28_p12 c4_B5_sub_28_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) c4_B5_sub_28_p14 c4_B5_sub_28_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11273046 15856744) (.lf 13422790 18897845)) (.spT (.lf 11240148 15806861) (.lf 13383618 18839087))) (.lf 17735045 24974681)) (.spT (.spC (.spT (.lf 11155123 15705853) (.lf 13344447 18781331)) (.spT (.lf 11127942 15713321) (.lf 13311931 18729306))) (.lf 17665902 24870967))) (.spC (.spT (.spC (.spT (.lf 11107972 15659157) (.lf 13288041 18669729)) (.spT (.lf 11075618 15512811) (.lf 13249338 18618125))) (.lf 17614180 24784808)) (.spT (.spC (.spT (.lf 11054018 15472564) (.lf 13223498 18571822)) (.spT (.lf 11021759 15430156) (.lf 13184908 18520369))) (.lf 17562727 24681901)))) (.spC (.spC (.spT (.spC (.spT (.lf 10989279 15385604) (.lf 13146053 18466711)) (.spT (.lf 10967857 15340359) (.lf 13120427 18415459))) (.lf 17493903 24578472)) (.spT (.spC (.spT (.lf 10941096 15295435) (.lf 13088414 18363032)) (.spT (.lf 10914397 15251819) (.lf 13056475 18311931))) (.lf 17442701 24476069))) (.spC (.spT (.spC (.spT (.lf 10893080 15209820) (.lf 13030974 18263954)) (.spT (.lf 10861135 15167824) (.lf 12992760 18213002))) (.lf 17391616 24390932)) (.spT (.spC (.spT (.lf 10738686 15024804) (.lf 12967470 18165363)) (.spT (.lf 10707133 14976878) (.lf 12929368 18108210))) (.lf 17340763 24306178))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10689716 14994888) (.lf 12908336 18070702)) (.spT (.lf 10663783 14952244) (.lf 12877020 18020597))) (.lf 17282581 24206472)) (.spT (.spC (.spT (.lf 10637786 14890443) (.lf 12845628 17976404)) (.spT (.lf 10617090 14846464) (.lf 12820637 17926421))) (.lf 17240449 24122208))) (.spC (.spT (.spC (.spT (.lf 10596273 14786401) (.lf 12795499 17885311)) (.spT (.lf 10545548 14744108) (.lf 12764351 17835474))) (.lf 17189890 24038009)) (.spT (.spC (.spT (.lf 10519845 14704641) (.lf 12733240 17788473)) (.spT (.lf 10524139 14667179) (.lf 12708394 17744993))) (.lf 17139627 23954238)))) (.spC (.spC (.spT (.spC (.spT (.lf 10445309 14586263) (.lf 12672982 17705005)) (.spT (.lf 10425106 14543271) (.lf 12648469 17655980))) (.lf 17089933 23871212)) (.spT (.spC (.spT (.lf 10408469 14506984) (.lf 12628285 17614726)) (.spT (.lf 10383021 14471356) (.lf 12597409 17571500))) (.lf 17039913 23787847))) (.spC (.spT (.spC (.spT (.lf 10364258 14430959) (.lf 12574645 17525501)) (.spT (.lf 10344153 14400372) (.lf 12550252 17488911))) (.lf 17006665 23721349)) (.spT (.spC (.spT (.lf 10323930 14353916) (.lf 12525716 17436417)) (.spT (.lf 10269467 14302019) (.lf 12489234 17399934))) (.lf 16956937 23638471)))))) = true) ∧
    (evalC4Tree fn4_B5_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10250442 14269708) (.lf 12466095 17361884)) (.spT (.lf 10211172 14207465) (.lf 12447905 17319441))) (.lf 16909057 23558552)) (.spT (.spC (.spT (.lf 10186284 14179392) (.lf 12417565 17283783)) (.spT (.lf 10166428 14137032) (.lf 12393360 17235371))) (.lf 16876064 23492566))) (.spC (.spT (.spC (.spT (.lf 10134531 14079128) (.lf 12369201 17195586)) (.spT (.lf 10102700 14049006) (.lf 12345066 17159384))) (.lf 16826735 23410356)) (.spT (.spC (.spT (.lf 10082988 14014932) (.lf 12320978 17119241)) (.spT (.lf 10049091 13969838) (.lf 12308934 17095153))) (.lf 16793902 23344690)))) (.spC (.spC (.spT (.spC (.spT (.lf 10019573 13939213) (.lf 12272778 17055348)) (.spT (.lf 9999965 13897277) (.lf 12248761 17007314))) (.lf 16744572 23262511)) (.spT (.spC (.spT (.lf 9980453 13838314) (.lf 12224861 16966159)) (.spT (.lf 9960883 13832322) (.lf 12200891 16930204))) (.lf 16711900 23197167))) (.spC (.spT (.spC (.spT (.lf 9946788 13798682) (.lf 12183626 16892181)) (.spT (.lf 9927474 13721703) (.lf 12159969 16856695))) (.lf 16671179 23132045)) (.spT (.spC (.spT (.lf 9889217 13697119) (.lf 12142156 16827518)) (.spT (.lf 9865179 13657505) (.lf 12112642 16780296))) (.lf 16638666 23067018))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9827066 13612473) (.lf 12094850 16754299)) (.spT (.lf 9817497 13580202) (.lf 12083073 16718969))) (.lf 16598049 23002121)) (.spT (.spC (.spT (.lf 9788791 13525089) (.lf 12047743 16678209)) (.spT (.lf 9774466 13494442) (.lf 12030112 16642948))) (.lf 16565662 22937348))) (.spC (.spT (.spC (.spT (.lf 9755436 13474698) (.lf 12006690 16617074)) (.spT (.lf 9745909 13442591) (.lf 11994965 16581898))) (.lf 16525337 22872828)) (.spT (.spC (.spT (.lf 9722127 13411198) (.lf 11965694 16542844)) (.spT (.lf 9679776 13370585) (.lf 11942278 16519428))) (.lf 16501142 22824437)))) (.spC (.spC (.spT (.spC (.spT (.lf 9646109 13336269) (.lf 11929488 16481739)) (.spT (.lf 9632096 13282910) (.lf 11912157 16447077))) (.lf 16460910 22760073)) (.spT (.spC (.spT (.lf 9613301 13260228) (.lf 11888914 16418220)) (.spT (.lf 9603977 13228696) (.lf 11877382 16383626))) (.lf 16428791 22695836))) (.spC (.spT (.spC (.spT (.lf 9575932 13205652) (.lf 11842698 16351369)) (.spT (.lf 9566626 13174182) (.lf 11831189 16316842))) (.lf 21008317 28916628)) (.spT (.spC (.spT (.lf 9547959 13148149) (.lf 11808104 16284677)) (.spT (.lf 9529383 13119792) (.lf 11785131 16250218))) (.lf 20967325 28848392)))))) = true) :=
  ⟨c4_B5_sub_27, c4_B5_sub_28⟩
