-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P01_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:18:19.438849+00:00
-- url     : https://prove2.me/submissions/1e5d242b-8220-4915-be4e-01518c2345d6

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
import Definitions.hex_ce.hex_48.Def_YuHalf_Cert_Data_C4_B7_Base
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

private theorem c4_B7_sub_51_p0 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10368888 14792476) (.lf 12580263 17937541)) (.spT (.lf 10348666 14749540) (.lf 12555728 17888472))) (.lf 21401690 30632333)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_51_p1 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10333529 14704816) (.lf 12537362 17839157)) (.spT (.lf 10313366 14668121) (.lf 12512899 17796346))) (.lf 21405382 30447902)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_51_p2 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10244440 14581286) (.lf 12488460 17752184)) (.spT (.lf 10229433 14543246) (.lf 12470166 17709499))) (.lf 21342712 30330112)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_51_p3 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10210081 14504972) (.lf 12446575 17665235)) (.spT (.lf 10195183 14467207) (.lf 12428414 17622859))) (.lf 21301068 30284793)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_51_p4 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10174993 14428903) (.lf 12403800 17578305)) (.spT (.lf 10160139 14391249) (.lf 12385693 17536054))) (.lf 21303946 30166650)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_51_p5 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10140275 14359484) (.lf 12361478 17498141)) (.spT (.lf 10120528 14317451) (.lf 12337405 17449995))) (.lf 21241593 30049642)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_51_p6 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10105765 14282593) (.lf 12319409 17410568)) (.spT (.lf 10090984 14245123) (.lf 12301390 17368522))) (.lf 21200267 29955670)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_51_p7 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10071311 14206741) (.lf 12277407 17324052)) (.spT (.lf 10032621 14145418) (.lf 12259432 17282108))) (.lf 21148610 29850569)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_51_p8 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9994632 14087995) (.lf 12242229 17244194)) (.spT (.lf 9975112 14058293) (.lf 12218318 17208328))) (.lf 21098310 29746896)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_51_p9 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9955648 14019253) (.lf 12194478 17163142)) (.spT (.lf 9945907 13986533) (.lf 12182546 17127346))) (.lf 21057142 29653380)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_51_p10 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9926500 13955316) (.lf 12158775 17090000)) (.spT (.lf 9911931 13918277) (.lf 12140929 17048361))) (.lf 20995491 29537721)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_51_p11 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9897437 13889785) (.lf 12123177 17015291)) (.spT (.lf 9882896 13852818) (.lf 12105366 16973733))) (.lf 20954525 29444661)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_51_p12 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9868327 13818228) (.lf 12087521 16934542)) (.spT (.lf 9848978 13776936) (.lf 12063819 16887140))) (.lf 20913377 29351355)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_51_p13 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9839397 13758829) (.lf 12052085 16866007)) (.spT (.lf 9829741 13726396) (.lf 12040257 16830525))) (.lf 20872531 29258568)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_51_p14 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9811158 13688040) (.lf 12017495 16786300)) (.spT (.lf 9778175 13632565) (.lf 12005816 16751264))) (.lf 20960575 29294933)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_51_p15 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9735692 13582105) (.lf 11982390 16718121)) (.spT (.lf 9716751 13553238) (.lf 11959078 16683153))) (.lf 20919676 29202347)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_51 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10368888 14792476) (.lf 12580263 17937541)) (.spT (.lf 10348666 14749540) (.lf 12555728 17888472))) (.lf 21401690 30632333)) (.spT (.spC (.spT (.lf 10333529 14704816) (.lf 12537362 17839157)) (.spT (.lf 10313366 14668121) (.lf 12512899 17796346))) (.lf 21405382 30447902))) (.spC (.spT (.spC (.spT (.lf 10244440 14581286) (.lf 12488460 17752184)) (.spT (.lf 10229433 14543246) (.lf 12470166 17709499))) (.lf 21342712 30330112)) (.spT (.spC (.spT (.lf 10210081 14504972) (.lf 12446575 17665235)) (.spT (.lf 10195183 14467207) (.lf 12428414 17622859))) (.lf 21301068 30284793)))) (.spC (.spC (.spT (.spC (.spT (.lf 10174993 14428903) (.lf 12403800 17578305)) (.spT (.lf 10160139 14391249) (.lf 12385693 17536054))) (.lf 21303946 30166650)) (.spT (.spC (.spT (.lf 10140275 14359484) (.lf 12361478 17498141)) (.spT (.lf 10120528 14317451) (.lf 12337405 17449995))) (.lf 21241593 30049642))) (.spC (.spT (.spC (.spT (.lf 10105765 14282593) (.lf 12319409 17410568)) (.spT (.lf 10090984 14245123) (.lf 12301390 17368522))) (.lf 21200267 29955670)) (.spT (.spC (.spT (.lf 10071311 14206741) (.lf 12277407 17324052)) (.spT (.lf 10032621 14145418) (.lf 12259432 17282108))) (.lf 21148610 29850569))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9994632 14087995) (.lf 12242229 17244194)) (.spT (.lf 9975112 14058293) (.lf 12218318 17208328))) (.lf 21098310 29746896)) (.spT (.spC (.spT (.lf 9955648 14019253) (.lf 12194478 17163142)) (.spT (.lf 9945907 13986533) (.lf 12182546 17127346))) (.lf 21057142 29653380))) (.spC (.spT (.spC (.spT (.lf 9926500 13955316) (.lf 12158775 17090000)) (.spT (.lf 9911931 13918277) (.lf 12140929 17048361))) (.lf 20995491 29537721)) (.spT (.spC (.spT (.lf 9897437 13889785) (.lf 12123177 17015291)) (.spT (.lf 9882896 13852818) (.lf 12105366 16973733))) (.lf 20954525 29444661)))) (.spC (.spC (.spT (.spC (.spT (.lf 9868327 13818228) (.lf 12087521 16934542)) (.spT (.lf 9848978 13776936) (.lf 12063819 16887140))) (.lf 20913377 29351355)) (.spT (.spC (.spT (.lf 9839397 13758829) (.lf 12052085 16866007)) (.spT (.lf 9829741 13726396) (.lf 12040257 16830525))) (.lf 20872531 29258568))) (.spC (.spT (.spC (.spT (.lf 9811158 13688040) (.lf 12017495 16786300)) (.spT (.lf 9778175 13632565) (.lf 12005816 16751264))) (.lf 20960575 29294933)) (.spT (.spC (.spT (.lf 9735692 13582105) (.lf 11982390 16718121)) (.spT (.lf 9716751 13553238) (.lf 11959078 16683153))) (.lf 20919676 29202347)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) c4_B7_sub_51_p0 c4_B7_sub_51_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) c4_B7_sub_51_p2 c4_B7_sub_51_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) c4_B7_sub_51_p4 c4_B7_sub_51_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) c4_B7_sub_51_p6 c4_B7_sub_51_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) c4_B7_sub_51_p8 c4_B7_sub_51_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) c4_B7_sub_51_p10 c4_B7_sub_51_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) c4_B7_sub_51_p12 c4_B7_sub_51_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) c4_B7_sub_51_p14 c4_B7_sub_51_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10368888 14792476) (.lf 12580263 17937541)) (.spT (.lf 10348666 14749540) (.lf 12555728 17888472))) (.lf 21401690 30632333)) (.spT (.spC (.spT (.lf 10333529 14704816) (.lf 12537362 17839157)) (.spT (.lf 10313366 14668121) (.lf 12512899 17796346))) (.lf 21405382 30447902))) (.spC (.spT (.spC (.spT (.lf 10244440 14581286) (.lf 12488460 17752184)) (.spT (.lf 10229433 14543246) (.lf 12470166 17709499))) (.lf 21342712 30330112)) (.spT (.spC (.spT (.lf 10210081 14504972) (.lf 12446575 17665235)) (.spT (.lf 10195183 14467207) (.lf 12428414 17622859))) (.lf 21301068 30284793)))) (.spC (.spC (.spT (.spC (.spT (.lf 10174993 14428903) (.lf 12403800 17578305)) (.spT (.lf 10160139 14391249) (.lf 12385693 17536054))) (.lf 21303946 30166650)) (.spT (.spC (.spT (.lf 10140275 14359484) (.lf 12361478 17498141)) (.spT (.lf 10120528 14317451) (.lf 12337405 17449995))) (.lf 21241593 30049642))) (.spC (.spT (.spC (.spT (.lf 10105765 14282593) (.lf 12319409 17410568)) (.spT (.lf 10090984 14245123) (.lf 12301390 17368522))) (.lf 21200267 29955670)) (.spT (.spC (.spT (.lf 10071311 14206741) (.lf 12277407 17324052)) (.spT (.lf 10032621 14145418) (.lf 12259432 17282108))) (.lf 21148610 29850569))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9994632 14087995) (.lf 12242229 17244194)) (.spT (.lf 9975112 14058293) (.lf 12218318 17208328))) (.lf 21098310 29746896)) (.spT (.spC (.spT (.lf 9955648 14019253) (.lf 12194478 17163142)) (.spT (.lf 9945907 13986533) (.lf 12182546 17127346))) (.lf 21057142 29653380))) (.spC (.spT (.spC (.spT (.lf 9926500 13955316) (.lf 12158775 17090000)) (.spT (.lf 9911931 13918277) (.lf 12140929 17048361))) (.lf 20995491 29537721)) (.spT (.spC (.spT (.lf 9897437 13889785) (.lf 12123177 17015291)) (.spT (.lf 9882896 13852818) (.lf 12105366 16973733))) (.lf 20954525 29444661)))) (.spC (.spC (.spT (.spC (.spT (.lf 9868327 13818228) (.lf 12087521 16934542)) (.spT (.lf 9848978 13776936) (.lf 12063819 16887140))) (.lf 20913377 29351355)) (.spT (.spC (.spT (.lf 9839397 13758829) (.lf 12052085 16866007)) (.spT (.lf 9829741 13726396) (.lf 12040257 16830525))) (.lf 20872531 29258568))) (.spC (.spT (.spC (.spT (.lf 9811158 13688040) (.lf 12017495 16786300)) (.spT (.lf 9778175 13632565) (.lf 12005816 16751264))) (.lf 20960575 29294933)) (.spT (.spC (.spT (.lf 9735692 13582105) (.lf 11982390 16718121)) (.spT (.lf 9716751 13553238) (.lf 11959078 16683153))) (.lf 20919676 29202347)))))) = true) :=
  c4_B7_sub_51
