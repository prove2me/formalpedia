-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P05_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:36:40.530308+00:00
-- url     : https://prove2.me/submissions/8889e3db-c267-4a85-b2df-630234389e21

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

private theorem c4_B0d_sub_96_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9854390 9854390) (.lf 12360318 12360318)) (.spT (.lf 9842062 9842062) (.lf 12347767 12347767))) (.spC (.spT (.lf 14866246 14866246) (.lf 15783379 16426065)) (.spT (.lf 14853472 14853472) (.lf 15775676 16410659)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_96_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9829783 9829783) (.lf 12335269 12335269)) (.spT (.lf 9817553 9817553) (.lf 12322825 12322825))) (.spC (.spT (.lf 14840756 14840756) (.lf 15760285 16395065)) (.spT (.lf 14828098 14828098) (.lf 15744909 16379689)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_96_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21124392 21124392) (.lf 26136024 26136024)) (.spT (.lf 21097868 21097868) (.lf 26108626 26108626))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_96_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9805372 9805372) (.lf 12310434 12310434)) (.spT (.lf 9793239 9793239) (.lf 12298097 12298097))) (.spC (.spT (.lf 14815497 14815497) (.lf 15739972 16372800)) (.spT (.lf 14802954 14802954) (.lf 15724601 16357429)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_96_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9781155 9781155) (.lf 12285811 12285811)) (.spT (.lf 9769120 9769120) (.lf 12273578 12273578))) (.spC (.spT (.lf 14790467 14790467) (.lf 15709409 16342036)) (.spT (.lf 14778037 14778037) (.lf 15701739 16334365)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_96_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21071617 21071617) (.lf 26081536 26081536)) (.spT (.lf 21045636 21045636) (.lf 26054750 26054750))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_96_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9757131 9757131) (.lf 12261397 12261397)) (.spT (.lf 9745191 9745191) (.lf 12249268 12249268))) (.spC (.spT (.lf 14765663 14765663) (.lf 15691105 16315194)) (.spT (.lf 14753345 14753345) (.lf 15675811 16307548)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_96_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9733298 9733298) (.lf 12237190 12237190)) (.spT (.lf 9721451 9721451) (.lf 12225163 12225163))) (.spC (.spT (.lf 14741082 14741082) (.lf 15663516 16287405)) (.spT (.lf 14728875 14728875) (.lf 15655871 16279760)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_96_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21019923 21019923) (.lf 26028265 26028265)) (.spT (.lf 20994475 20994475) (.lf 26002077 26002077))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_96_p9 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9709652 9709652) (.lf 12213187 12213187)) (.spT (.lf 9697899 9697899) (.lf 12201261 12201261))) (.spC (.spT (.lf 14716722 14716722) (.lf 15640530 16264820)) (.spT (.lf 14704624 14704624) (.lf 15632901 16257191)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_96_p10 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9686192 9686192) (.lf 12189386 12189386)) (.spT (.lf 9674531 9674531) (.lf 12177561 12177561))) (.spC (.spT (.lf 14692581 14692581) (.lf 15617694 16241883)) (.spT (.lf 14680591 14680591) (.lf 15610072 16226639)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_96_p11 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20969287 20969287) (.lf 25976184 25976184)) (.spT (.lf 20944358 20944358) (.lf 25950582 25950582))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_96 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9854390 9854390) (.lf 12360318 12360318)) (.spT (.lf 9842062 9842062) (.lf 12347767 12347767))) (.spC (.spT (.lf 14866246 14866246) (.lf 15783379 16426065)) (.spT (.lf 14853472 14853472) (.lf 15775676 16410659)))) (.spT (.spC (.spT (.lf 9829783 9829783) (.lf 12335269 12335269)) (.spT (.lf 9817553 9817553) (.lf 12322825 12322825))) (.spC (.spT (.lf 14840756 14840756) (.lf 15760285 16395065)) (.spT (.lf 14828098 14828098) (.lf 15744909 16379689))))) (.spC (.spT (.lf 21124392 21124392) (.lf 26136024 26136024)) (.spT (.lf 21097868 21097868) (.lf 26108626 26108626)))) (.spT (.spC (.spT (.spC (.spT (.lf 9805372 9805372) (.lf 12310434 12310434)) (.spT (.lf 9793239 9793239) (.lf 12298097 12298097))) (.spC (.spT (.lf 14815497 14815497) (.lf 15739972 16372800)) (.spT (.lf 14802954 14802954) (.lf 15724601 16357429)))) (.spT (.spC (.spT (.lf 9781155 9781155) (.lf 12285811 12285811)) (.spT (.lf 9769120 9769120) (.lf 12273578 12273578))) (.spC (.spT (.lf 14790467 14790467) (.lf 15709409 16342036)) (.spT (.lf 14778037 14778037) (.lf 15701739 16334365))))) (.spC (.spT (.lf 21071617 21071617) (.lf 26081536 26081536)) (.spT (.lf 21045636 21045636) (.lf 26054750 26054750))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9757131 9757131) (.lf 12261397 12261397)) (.spT (.lf 9745191 9745191) (.lf 12249268 12249268))) (.spC (.spT (.lf 14765663 14765663) (.lf 15691105 16315194)) (.spT (.lf 14753345 14753345) (.lf 15675811 16307548)))) (.spT (.spC (.spT (.lf 9733298 9733298) (.lf 12237190 12237190)) (.spT (.lf 9721451 9721451) (.lf 12225163 12225163))) (.spC (.spT (.lf 14741082 14741082) (.lf 15663516 16287405)) (.spT (.lf 14728875 14728875) (.lf 15655871 16279760))))) (.spC (.spT (.lf 21019923 21019923) (.lf 26028265 26028265)) (.spT (.lf 20994475 20994475) (.lf 26002077 26002077)))) (.spT (.spC (.spT (.spC (.spT (.lf 9709652 9709652) (.lf 12213187 12213187)) (.spT (.lf 9697899 9697899) (.lf 12201261 12201261))) (.spC (.spT (.lf 14716722 14716722) (.lf 15640530 16264820)) (.spT (.lf 14704624 14704624) (.lf 15632901 16257191)))) (.spT (.spC (.spT (.lf 9686192 9686192) (.lf 12189386 12189386)) (.spT (.lf 9674531 9674531) (.lf 12177561 12177561))) (.spC (.spT (.lf 14692581 14692581) (.lf 15617694 16241883)) (.spT (.lf 14680591 14680591) (.lf 15610072 16226639))))) (.spC (.spT (.lf 20969287 20969287) (.lf 25976184 25976184)) (.spT (.lf 20944358 20944358) (.lf 25950582 25950582)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩) (by decide +kernel) c4_B0d_sub_96_p0 c4_B0d_sub_96_p1) c4_B0d_sub_96_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩) (by decide +kernel) c4_B0d_sub_96_p3 c4_B0d_sub_96_p4) c4_B0d_sub_96_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩) (by decide +kernel) c4_B0d_sub_96_p6 c4_B0d_sub_96_p7) c4_B0d_sub_96_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩) (by decide +kernel) c4_B0d_sub_96_p9 c4_B0d_sub_96_p10) c4_B0d_sub_96_p11)))

private theorem c4_B0d_sub_97_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42043887 42043887) (.lf 53223696 53223696)) (.spT (.lf 41897316 41897316) (.lf 53052744 53052744))) (.spT (.lf 41681980 41681980) (.lf 52801711 52801711))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_97_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 41403027 41403027) (.lf 52476739 52476739)) (.spT (.lf 41133029 41133029) (.lf 52162452 52162452))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_97_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40871603 40871603) (.lf 51858391 51858391)) (.spT (.lf 40618386 40618386) (.lf 51564125 51564125))) (.spC (.spT (.lf 40373038 40373038) (.lf 51279244 51279244)) (.spT (.lf 40135235 40135235) (.lf 51003363 51003363)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_97_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39904673 39904673) (.lf 50736119 50736119)) (.spT (.lf 39681062 39681062) (.lf 50477166 50477166))) (.spC (.spT (.lf 39464129 39464129) (.lf 50226176 50226176)) (.spT (.lf 39253616 39253616) (.lf 49982842 49982842)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_97_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39049275 39049275) (.lf 49746869 49746869)) (.spT (.lf 38850875 38850875) (.lf 49517978 49517978))) (.spC (.spT (.lf 38658193 38658193) (.lf 49295906 49295906)) (.spT (.lf 38471019 38471019) (.lf 49080400 49080400)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_97_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38289153 38289153) (.lf 48871221 48871221)) (.spT (.lf 38112403 38112403) (.lf 48668143 48668143))) (.spC (.spT (.lf 37940590 37940590) (.lf 48470948 48470948)) (.spT (.lf 37773539 37773539) (.lf 48279430 48279430)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_97_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37611086 37611086) (.lf 48093393 48093393)) (.spT (.lf 37453075 37453075) (.lf 47912649 47912649))) (.spC (.spT (.lf 37299354 37299354) (.lf 47737018 47737018)) (.spT (.lf 37149781 37149781) (.lf 47566331 47566331)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_97_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37004219 37004219) (.lf 47400423 47400423)) (.spT (.lf 36862537 36862537) (.lf 47239139 47239139))) (.spC (.spT (.lf 36724610 36724610) (.lf 47082329 47082329)) (.spT (.lf 36590318 36590318) (.lf 46929850 46929850)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_97_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35642161 37273767) (.lf 46781567 46781567)) (.spT (.lf 35498318 37130738) (.lf 46637347 46637347))) (.spC (.spT (.lf 35377281 37010645) (.lf 46497066 46497066)) (.spT (.lf 35217293 36890904) (.lf 46360603 46360603)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_97 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42043887 42043887) (.lf 53223696 53223696)) (.spT (.lf 41897316 41897316) (.lf 53052744 53052744))) (.spT (.lf 41681980 41681980) (.lf 52801711 52801711))) (.spC (.spT (.lf 41403027 41403027) (.lf 52476739 52476739)) (.spT (.lf 41133029 41133029) (.lf 52162452 52162452)))) (.spC (.spC (.spT (.lf 40871603 40871603) (.lf 51858391 51858391)) (.spT (.lf 40618386 40618386) (.lf 51564125 51564125))) (.spC (.spT (.lf 40373038 40373038) (.lf 51279244 51279244)) (.spT (.lf 40135235 40135235) (.lf 51003363 51003363))))) (.spC (.spC (.spC (.spT (.lf 39904673 39904673) (.lf 50736119 50736119)) (.spT (.lf 39681062 39681062) (.lf 50477166 50477166))) (.spC (.spT (.lf 39464129 39464129) (.lf 50226176 50226176)) (.spT (.lf 39253616 39253616) (.lf 49982842 49982842)))) (.spC (.spC (.spT (.lf 39049275 39049275) (.lf 49746869 49746869)) (.spT (.lf 38850875 38850875) (.lf 49517978 49517978))) (.spC (.spT (.lf 38658193 38658193) (.lf 49295906 49295906)) (.spT (.lf 38471019 38471019) (.lf 49080400 49080400)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38289153 38289153) (.lf 48871221 48871221)) (.spT (.lf 38112403 38112403) (.lf 48668143 48668143))) (.spC (.spT (.lf 37940590 37940590) (.lf 48470948 48470948)) (.spT (.lf 37773539 37773539) (.lf 48279430 48279430)))) (.spC (.spC (.spT (.lf 37611086 37611086) (.lf 48093393 48093393)) (.spT (.lf 37453075 37453075) (.lf 47912649 47912649))) (.spC (.spT (.lf 37299354 37299354) (.lf 47737018 47737018)) (.spT (.lf 37149781 37149781) (.lf 47566331 47566331))))) (.spC (.spC (.spC (.spT (.lf 37004219 37004219) (.lf 47400423 47400423)) (.spT (.lf 36862537 36862537) (.lf 47239139 47239139))) (.spC (.spT (.lf 36724610 36724610) (.lf 47082329 47082329)) (.spT (.lf 36590318 36590318) (.lf 46929850 46929850)))) (.spC (.spC (.spT (.lf 35642161 37273767) (.lf 46781567 46781567)) (.spT (.lf 35498318 37130738) (.lf 46637347 46637347))) (.spC (.spT (.lf 35377281 37010645) (.lf 46497066 46497066)) (.spT (.lf 35217293 36890904) (.lf 46360603 46360603))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) c4_B0d_sub_97_p0 c4_B0d_sub_97_p1) c4_B0d_sub_97_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) c4_B0d_sub_97_p3 c4_B0d_sub_97_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) c4_B0d_sub_97_p5 c4_B0d_sub_97_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) c4_B0d_sub_97_p7 c4_B0d_sub_97_p8)))

private theorem c4_B0d_sub_98_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35101376 36769511) (.lf 46227843 46227843)) (.spT (.lf 34981576 36650513) (.lf 46098676 46098676))) (.spC (.spT (.lf 34879215 36548838) (.lf 45972994 45972994)) (.spT (.lf 34777180 36447485) (.lf 45850697 45850697)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_98_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34692825 36324976) (.lf 45731687 45731687)) (.spT (.lf 34591334 36224278) (.lf 45615868 45615868))) (.spC (.spT (.lf 34468576 36121377) (.lf 45503151 45503151)) (.spT (.lf 34346088 35980216) (.lf 45393448 45393448)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_98_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 34262160 35896885) (.lf 45286677 45286677)) (.spT (.lf 34178594 35794736) (.lf 45182756 45182756))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_98_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 34095191 35692823) (.lf 45081608 45081608)) (.spT (.spC (.lf 34028664 35626743) (.lf 34028664 35626743)) (.lf 44983158 44983158))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_98_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 33929518 35528114) (.lf 33929518 35528114)) (.lf 44887334 44887334)) (.spT (.spC (.lf 33879865 35459837) (.lf 33879865 35459837)) (.lf 44794066 44794066))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_98_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 33813726 35375257) (.lf 33813726 35375257)) (.lf 44703289 44703289)) (.spT (.spC (.lf 33731293 35217917) (.lf 33731293 35217917)) (.lf 44614937 44614937))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_98 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 35101376 36769511) (.lf 46227843 46227843)) (.spT (.lf 34981576 36650513) (.lf 46098676 46098676))) (.spC (.spT (.lf 34879215 36548838) (.lf 45972994 45972994)) (.spT (.lf 34777180 36447485) (.lf 45850697 45850697)))) (.spC (.spC (.spT (.lf 34692825 36324976) (.lf 45731687 45731687)) (.spT (.lf 34591334 36224278) (.lf 45615868 45615868))) (.spC (.spT (.lf 34468576 36121377) (.lf 45503151 45503151)) (.spT (.lf 34346088 35980216) (.lf 45393448 45393448))))) (.spC (.spC (.spC (.spT (.lf 34262160 35896885) (.lf 45286677 45286677)) (.spT (.lf 34178594 35794736) (.lf 45182756 45182756))) (.spC (.spT (.lf 34095191 35692823) (.lf 45081608 45081608)) (.spT (.spC (.lf 34028664 35626743) (.lf 34028664 35626743)) (.lf 44983158 44983158)))) (.spC (.spC (.spT (.spC (.lf 33929518 35528114) (.lf 33929518 35528114)) (.lf 44887334 44887334)) (.spT (.spC (.lf 33879865 35459837) (.lf 33879865 35459837)) (.lf 44794066 44794066))) (.spC (.spT (.spC (.lf 33813726 35375257) (.lf 33813726 35375257)) (.lf 44703289 44703289)) (.spT (.spC (.lf 33731293 35217917) (.lf 33731293 35217917)) (.lf 44614937 44614937)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) c4_B0d_sub_98_p0 c4_B0d_sub_98_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) c4_B0d_sub_98_p2 c4_B0d_sub_98_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) c4_B0d_sub_98_p4 c4_B0d_sub_98_p5)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9854390 9854390) (.lf 12360318 12360318)) (.spT (.lf 9842062 9842062) (.lf 12347767 12347767))) (.spC (.spT (.lf 14866246 14866246) (.lf 15783379 16426065)) (.spT (.lf 14853472 14853472) (.lf 15775676 16410659)))) (.spT (.spC (.spT (.lf 9829783 9829783) (.lf 12335269 12335269)) (.spT (.lf 9817553 9817553) (.lf 12322825 12322825))) (.spC (.spT (.lf 14840756 14840756) (.lf 15760285 16395065)) (.spT (.lf 14828098 14828098) (.lf 15744909 16379689))))) (.spC (.spT (.lf 21124392 21124392) (.lf 26136024 26136024)) (.spT (.lf 21097868 21097868) (.lf 26108626 26108626)))) (.spT (.spC (.spT (.spC (.spT (.lf 9805372 9805372) (.lf 12310434 12310434)) (.spT (.lf 9793239 9793239) (.lf 12298097 12298097))) (.spC (.spT (.lf 14815497 14815497) (.lf 15739972 16372800)) (.spT (.lf 14802954 14802954) (.lf 15724601 16357429)))) (.spT (.spC (.spT (.lf 9781155 9781155) (.lf 12285811 12285811)) (.spT (.lf 9769120 9769120) (.lf 12273578 12273578))) (.spC (.spT (.lf 14790467 14790467) (.lf 15709409 16342036)) (.spT (.lf 14778037 14778037) (.lf 15701739 16334365))))) (.spC (.spT (.lf 21071617 21071617) (.lf 26081536 26081536)) (.spT (.lf 21045636 21045636) (.lf 26054750 26054750))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9757131 9757131) (.lf 12261397 12261397)) (.spT (.lf 9745191 9745191) (.lf 12249268 12249268))) (.spC (.spT (.lf 14765663 14765663) (.lf 15691105 16315194)) (.spT (.lf 14753345 14753345) (.lf 15675811 16307548)))) (.spT (.spC (.spT (.lf 9733298 9733298) (.lf 12237190 12237190)) (.spT (.lf 9721451 9721451) (.lf 12225163 12225163))) (.spC (.spT (.lf 14741082 14741082) (.lf 15663516 16287405)) (.spT (.lf 14728875 14728875) (.lf 15655871 16279760))))) (.spC (.spT (.lf 21019923 21019923) (.lf 26028265 26028265)) (.spT (.lf 20994475 20994475) (.lf 26002077 26002077)))) (.spT (.spC (.spT (.spC (.spT (.lf 9709652 9709652) (.lf 12213187 12213187)) (.spT (.lf 9697899 9697899) (.lf 12201261 12201261))) (.spC (.spT (.lf 14716722 14716722) (.lf 15640530 16264820)) (.spT (.lf 14704624 14704624) (.lf 15632901 16257191)))) (.spT (.spC (.spT (.lf 9686192 9686192) (.lf 12189386 12189386)) (.spT (.lf 9674531 9674531) (.lf 12177561 12177561))) (.spC (.spT (.lf 14692581 14692581) (.lf 15617694 16241883)) (.spT (.lf 14680591 14680591) (.lf 15610072 16226639))))) (.spC (.spT (.lf 20969287 20969287) (.lf 25976184 25976184)) (.spT (.lf 20944358 20944358) (.lf 25950582 25950582)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42043887 42043887) (.lf 53223696 53223696)) (.spT (.lf 41897316 41897316) (.lf 53052744 53052744))) (.spT (.lf 41681980 41681980) (.lf 52801711 52801711))) (.spC (.spT (.lf 41403027 41403027) (.lf 52476739 52476739)) (.spT (.lf 41133029 41133029) (.lf 52162452 52162452)))) (.spC (.spC (.spT (.lf 40871603 40871603) (.lf 51858391 51858391)) (.spT (.lf 40618386 40618386) (.lf 51564125 51564125))) (.spC (.spT (.lf 40373038 40373038) (.lf 51279244 51279244)) (.spT (.lf 40135235 40135235) (.lf 51003363 51003363))))) (.spC (.spC (.spC (.spT (.lf 39904673 39904673) (.lf 50736119 50736119)) (.spT (.lf 39681062 39681062) (.lf 50477166 50477166))) (.spC (.spT (.lf 39464129 39464129) (.lf 50226176 50226176)) (.spT (.lf 39253616 39253616) (.lf 49982842 49982842)))) (.spC (.spC (.spT (.lf 39049275 39049275) (.lf 49746869 49746869)) (.spT (.lf 38850875 38850875) (.lf 49517978 49517978))) (.spC (.spT (.lf 38658193 38658193) (.lf 49295906 49295906)) (.spT (.lf 38471019 38471019) (.lf 49080400 49080400)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38289153 38289153) (.lf 48871221 48871221)) (.spT (.lf 38112403 38112403) (.lf 48668143 48668143))) (.spC (.spT (.lf 37940590 37940590) (.lf 48470948 48470948)) (.spT (.lf 37773539 37773539) (.lf 48279430 48279430)))) (.spC (.spC (.spT (.lf 37611086 37611086) (.lf 48093393 48093393)) (.spT (.lf 37453075 37453075) (.lf 47912649 47912649))) (.spC (.spT (.lf 37299354 37299354) (.lf 47737018 47737018)) (.spT (.lf 37149781 37149781) (.lf 47566331 47566331))))) (.spC (.spC (.spC (.spT (.lf 37004219 37004219) (.lf 47400423 47400423)) (.spT (.lf 36862537 36862537) (.lf 47239139 47239139))) (.spC (.spT (.lf 36724610 36724610) (.lf 47082329 47082329)) (.spT (.lf 36590318 36590318) (.lf 46929850 46929850)))) (.spC (.spC (.spT (.lf 35642161 37273767) (.lf 46781567 46781567)) (.spT (.lf 35498318 37130738) (.lf 46637347 46637347))) (.spC (.spT (.lf 35377281 37010645) (.lf 46497066 46497066)) (.spT (.lf 35217293 36890904) (.lf 46360603 46360603))))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 35101376 36769511) (.lf 46227843 46227843)) (.spT (.lf 34981576 36650513) (.lf 46098676 46098676))) (.spC (.spT (.lf 34879215 36548838) (.lf 45972994 45972994)) (.spT (.lf 34777180 36447485) (.lf 45850697 45850697)))) (.spC (.spC (.spT (.lf 34692825 36324976) (.lf 45731687 45731687)) (.spT (.lf 34591334 36224278) (.lf 45615868 45615868))) (.spC (.spT (.lf 34468576 36121377) (.lf 45503151 45503151)) (.spT (.lf 34346088 35980216) (.lf 45393448 45393448))))) (.spC (.spC (.spC (.spT (.lf 34262160 35896885) (.lf 45286677 45286677)) (.spT (.lf 34178594 35794736) (.lf 45182756 45182756))) (.spC (.spT (.lf 34095191 35692823) (.lf 45081608 45081608)) (.spT (.spC (.lf 34028664 35626743) (.lf 34028664 35626743)) (.lf 44983158 44983158)))) (.spC (.spC (.spT (.spC (.lf 33929518 35528114) (.lf 33929518 35528114)) (.lf 44887334 44887334)) (.spT (.spC (.lf 33879865 35459837) (.lf 33879865 35459837)) (.lf 44794066 44794066))) (.spC (.spT (.spC (.lf 33813726 35375257) (.lf 33813726 35375257)) (.lf 44703289 44703289)) (.spT (.spC (.lf 33731293 35217917) (.lf 33731293 35217917)) (.lf 44614937 44614937)))))) = true) :=
  ⟨c4_B0d_sub_96, c4_B0d_sub_97, c4_B0d_sub_98⟩
