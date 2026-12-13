-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P05_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:05:12.915279+00:00
-- url     : https://prove2.me/submissions/5052f560-9dab-4d4d-a019-bfea22b7f9fc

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

private theorem c4_B2b_sub_118_p0 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44987354 44987354) (.lf 49014622 51786180)) (.spT (.lf 44867890 44867890) (.lf 48895132 51618895))) (.spC (.spT (.lf 44750407 44750407) (.lf 48775759 51475694)) (.spT (.lf 44634874 44634874) (.lf 48680633 51333005)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_118_p1 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44521263 44521263) (.lf 48561445 51189941)) (.spT (.lf 44409546 44409546) (.lf 48443003 51024122))) (.spC (.spT (.lf 44299696 44299696) (.lf 48348594 50882475)) (.spT (.lf 44191685 44191685) (.lf 48254302 50764609)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_118_p2 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44085487 44085487) (.lf 48137887 50623877)) (.spT (.lf 43981078 43981078) (.lf 48043960 50482986))) (.spC (.spT (.lf 43878432 43878432) (.lf 47950215 50365714)) (.spT (.lf 43777525 43777525) (.lf 47856654 50225372)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_118_p3 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43678334 43678334) (.lf 47763273 50108463)) (.spT (.lf 43580836 43580836) (.lf 47670077 49968668))) (.spC (.spT (.lf 43485008 43485008) (.lf 47577062 49852309)) (.spT (.lf 43390828 43390828) (.lf 47484228 49713059)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_118_p4 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43298276 43298276) (.lf 47395118 49577240)) (.spT (.lf 43207330 43207330) (.lf 47325759 49461642))) (.spC (.spT (.lf 43117970 43117970) (.lf 47233371 49346269)) (.spT (.lf 43030176 43030176) (.lf 47141253 49231122)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_118_p5 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42943929 42943929) (.lf 47072568 49139542)) (.spT (.lf 42859210 42859210) (.lf 46980719 49001768))) (.spC (.spT (.lf 42776001 42776001) (.lf 46911832 48909886)) (.spT (.lf 42694284 42694284) (.lf 46843181 48795467)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_118_p6 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42614041 42614041) (.lf 46773496 48702505)) (.spT (.lf 42535256 42535256) (.lf 46705047 48588423))) (.spC (.spT (.lf 42457912 42457912) (.lf 46613859 48497180)) (.spT (.lf 42381992 42381992) (.lf 46545644 48383488)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_118_p7 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42307481 42307481) (.lf 46477561 48269972)) (.spT (.lf 42234363 42234363) (.lf 46409545 48179284))) (.spC (.spT (.lf 42162624 42162624) (.lf 46341618 48088685)) (.spT (.lf 42092248 42092248) (.lf 46296362 47998174)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_118 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 44987354 44987354) (.lf 49014622 51786180)) (.spT (.lf 44867890 44867890) (.lf 48895132 51618895))) (.spC (.spT (.lf 44750407 44750407) (.lf 48775759 51475694)) (.spT (.lf 44634874 44634874) (.lf 48680633 51333005)))) (.spC (.spC (.spT (.lf 44521263 44521263) (.lf 48561445 51189941)) (.spT (.lf 44409546 44409546) (.lf 48443003 51024122))) (.spC (.spT (.lf 44299696 44299696) (.lf 48348594 50882475)) (.spT (.lf 44191685 44191685) (.lf 48254302 50764609))))) (.spC (.spC (.spC (.spT (.lf 44085487 44085487) (.lf 48137887 50623877)) (.spT (.lf 43981078 43981078) (.lf 48043960 50482986))) (.spC (.spT (.lf 43878432 43878432) (.lf 47950215 50365714)) (.spT (.lf 43777525 43777525) (.lf 47856654 50225372)))) (.spC (.spC (.spT (.lf 43678334 43678334) (.lf 47763273 50108463)) (.spT (.lf 43580836 43580836) (.lf 47670077 49968668))) (.spC (.spT (.lf 43485008 43485008) (.lf 47577062 49852309)) (.spT (.lf 43390828 43390828) (.lf 47484228 49713059)))))) (.spC (.spC (.spC (.spC (.spT (.lf 43298276 43298276) (.lf 47395118 49577240)) (.spT (.lf 43207330 43207330) (.lf 47325759 49461642))) (.spC (.spT (.lf 43117970 43117970) (.lf 47233371 49346269)) (.spT (.lf 43030176 43030176) (.lf 47141253 49231122)))) (.spC (.spC (.spT (.lf 42943929 42943929) (.lf 47072568 49139542)) (.spT (.lf 42859210 42859210) (.lf 46980719 49001768))) (.spC (.spT (.lf 42776001 42776001) (.lf 46911832 48909886)) (.spT (.lf 42694284 42694284) (.lf 46843181 48795467))))) (.spC (.spC (.spC (.spT (.lf 42614041 42614041) (.lf 46773496 48702505)) (.spT (.lf 42535256 42535256) (.lf 46705047 48588423))) (.spC (.spT (.lf 42457912 42457912) (.lf 46613859 48497180)) (.spT (.lf 42381992 42381992) (.lf 46545644 48383488)))) (.spC (.spC (.spT (.lf 42307481 42307481) (.lf 46477561 48269972)) (.spT (.lf 42234363 42234363) (.lf 46409545 48179284))) (.spC (.spT (.lf 42162624 42162624) (.lf 46341618 48088685)) (.spT (.lf 42092248 42092248) (.lf 46296362 47998174))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B2b_sub_118_p0 c4_B2b_sub_118_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B2b_sub_118_p2 c4_B2b_sub_118_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B2b_sub_118_p4 c4_B2b_sub_118_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B2b_sub_118_p6 c4_B2b_sub_118_p7)))

private theorem c4_B2b_sub_119_p0 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 75141874 75141874) (.lf 83631893 88494276)) (.spT (.lf 74748875 74748875) (.lf 83306160 88005676))) (.spC (.spT (.lf 74368831 74368831) (.lf 82900419 87438651)) (.spT (.lf 74001365 74001365) (.lf 82496814 86954326)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_119_p1 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 73646120 73646120) (.lf 82175167 86471855)) (.spT (.lf 73302756 73302756) (.lf 81854796 86071391))) (.spC (.spT (.lf 72970948 72970948) (.lf 81535671 85592393)) (.spT (.lf 72650391 72650391) (.lf 81217794 85195046)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_119_p2 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 72340791 72340791) (.lf 80906894 84765668)) (.spT (.lf 72041869 72041869) (.lf 80670325 84331957))) (.spC (.spT (.lf 71753362 71753362) (.lf 80355359 83938288)) (.spT (.lf 71475018 71475018) (.lf 80120173 83585509)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_119_p3 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 71206596 71206596) (.lf 79884974 83232255)) (.spT (.lf 70947869 70947869) (.lf 79651392 82920812))) (.spC (.spT (.lf 70698620 70698620) (.lf 79379562 82532646)) (.spT (.lf 70458643 70458643) (.lf 79186048 82223024)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_119 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 75141874 75141874) (.lf 83631893 88494276)) (.spT (.lf 74748875 74748875) (.lf 83306160 88005676))) (.spC (.spT (.lf 74368831 74368831) (.lf 82900419 87438651)) (.spT (.lf 74001365 74001365) (.lf 82496814 86954326)))) (.spC (.spC (.spT (.lf 73646120 73646120) (.lf 82175167 86471855)) (.spT (.lf 73302756 73302756) (.lf 81854796 86071391))) (.spC (.spT (.lf 72970948 72970948) (.lf 81535671 85592393)) (.spT (.lf 72650391 72650391) (.lf 81217794 85195046))))) (.spC (.spC (.spC (.spT (.lf 72340791 72340791) (.lf 80906894 84765668)) (.spT (.lf 72041869 72041869) (.lf 80670325 84331957))) (.spC (.spT (.lf 71753362 71753362) (.lf 80355359 83938288)) (.spT (.lf 71475018 71475018) (.lf 80120173 83585509)))) (.spC (.spC (.spT (.lf 71206596 71206596) (.lf 79884974 83232255)) (.spT (.lf 70947869 70947869) (.lf 79651392 82920812))) (.spC (.spT (.lf 70698620 70698620) (.lf 79379562 82532646)) (.spT (.lf 70458643 70458643) (.lf 79186048 82223024)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B2b_sub_119_p0 c4_B2b_sub_119_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B2b_sub_119_p2 c4_B2b_sub_119_p3))

private theorem c4_B2b_sub_120_p0 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 129243047 137328289) (.lf 183429111 183429111)) (.spT (.lf 128578068 135640977) (.lf 181568520 181568520))) (.spC (.spT (.lf 126992212 134066579) (.lf 179829347 179829347)) (.spT (.lf 126003946 132650215) (.lf 178204925 178204925)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_120_p1 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 125032717 131249508) (.lf 176689225 176689225)) (.spT (.lf 124302954 129952525) (.lf 175276796 175276796))) (.spC (.spT (.lf 123737438 128966616) (.lf 173962701 173962701)) (.spT (.lf 123014532 127966735) (.lf 172742473 172742473)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_120 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 129243047 137328289) (.lf 183429111 183429111)) (.spT (.lf 128578068 135640977) (.lf 181568520 181568520))) (.spC (.spT (.lf 126992212 134066579) (.lf 179829347 179829347)) (.spT (.lf 126003946 132650215) (.lf 178204925 178204925)))) (.spC (.spC (.spT (.lf 125032717 131249508) (.lf 176689225 176689225)) (.spT (.lf 124302954 129952525) (.lf 175276796 175276796))) (.spC (.spT (.lf 123737438 128966616) (.lf 173962701 173962701)) (.spT (.lf 123014532 127966735) (.lf 172742473 172742473))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B2b_sub_120_p0 c4_B2b_sub_120_p1)

private theorem c4_B2b_sub_121_p0 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 242404330 258423920) (.spT (.lf 229295175 229295175) (.lf 241220715 256530136))) (.lf 350367987 350367987)) (.spT (.spC (.lf 238646123 252490825) (.spT (.lf 225047432 225047432) (.lf 237713912 251092508))) (.lf 343686359 343686359))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_121_p1 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 223133320 223133320) (.lf 235880738 248556654)) (.spT (.lf 221349623 221349623) (.lf 234501319 246142670))) (.lf 337863453 337863453)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_121_p2 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.lf 232221036 243416188) (.spT (.lf 218149135 218149135) (.lf 231767479 242055518))) (.lf 332815182 332815182)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_121 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 242404330 258423920) (.spT (.lf 229295175 229295175) (.lf 241220715 256530136))) (.lf 350367987 350367987)) (.spT (.spC (.lf 238646123 252490825) (.spT (.lf 225047432 225047432) (.lf 237713912 251092508))) (.lf 343686359 343686359))) (.spC (.spT (.spC (.spT (.lf 223133320 223133320) (.lf 235880738 248556654)) (.spT (.lf 221349623 221349623) (.lf 234501319 246142670))) (.lf 337863453 337863453)) (.spT (.spC (.lf 232221036 243416188) (.spT (.lf 218149135 218149135) (.lf 231767479 242055518))) (.lf 332815182 332815182)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B2b_sub_121_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B2b_sub_121_p1 c4_B2b_sub_121_p2))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 44987354 44987354) (.lf 49014622 51786180)) (.spT (.lf 44867890 44867890) (.lf 48895132 51618895))) (.spC (.spT (.lf 44750407 44750407) (.lf 48775759 51475694)) (.spT (.lf 44634874 44634874) (.lf 48680633 51333005)))) (.spC (.spC (.spT (.lf 44521263 44521263) (.lf 48561445 51189941)) (.spT (.lf 44409546 44409546) (.lf 48443003 51024122))) (.spC (.spT (.lf 44299696 44299696) (.lf 48348594 50882475)) (.spT (.lf 44191685 44191685) (.lf 48254302 50764609))))) (.spC (.spC (.spC (.spT (.lf 44085487 44085487) (.lf 48137887 50623877)) (.spT (.lf 43981078 43981078) (.lf 48043960 50482986))) (.spC (.spT (.lf 43878432 43878432) (.lf 47950215 50365714)) (.spT (.lf 43777525 43777525) (.lf 47856654 50225372)))) (.spC (.spC (.spT (.lf 43678334 43678334) (.lf 47763273 50108463)) (.spT (.lf 43580836 43580836) (.lf 47670077 49968668))) (.spC (.spT (.lf 43485008 43485008) (.lf 47577062 49852309)) (.spT (.lf 43390828 43390828) (.lf 47484228 49713059)))))) (.spC (.spC (.spC (.spC (.spT (.lf 43298276 43298276) (.lf 47395118 49577240)) (.spT (.lf 43207330 43207330) (.lf 47325759 49461642))) (.spC (.spT (.lf 43117970 43117970) (.lf 47233371 49346269)) (.spT (.lf 43030176 43030176) (.lf 47141253 49231122)))) (.spC (.spC (.spT (.lf 42943929 42943929) (.lf 47072568 49139542)) (.spT (.lf 42859210 42859210) (.lf 46980719 49001768))) (.spC (.spT (.lf 42776001 42776001) (.lf 46911832 48909886)) (.spT (.lf 42694284 42694284) (.lf 46843181 48795467))))) (.spC (.spC (.spC (.spT (.lf 42614041 42614041) (.lf 46773496 48702505)) (.spT (.lf 42535256 42535256) (.lf 46705047 48588423))) (.spC (.spT (.lf 42457912 42457912) (.lf 46613859 48497180)) (.spT (.lf 42381992 42381992) (.lf 46545644 48383488)))) (.spC (.spC (.spT (.lf 42307481 42307481) (.lf 46477561 48269972)) (.spT (.lf 42234363 42234363) (.lf 46409545 48179284))) (.spC (.spT (.lf 42162624 42162624) (.lf 46341618 48088685)) (.spT (.lf 42092248 42092248) (.lf 46296362 47998174))))))) = true) ∧
    (evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 75141874 75141874) (.lf 83631893 88494276)) (.spT (.lf 74748875 74748875) (.lf 83306160 88005676))) (.spC (.spT (.lf 74368831 74368831) (.lf 82900419 87438651)) (.spT (.lf 74001365 74001365) (.lf 82496814 86954326)))) (.spC (.spC (.spT (.lf 73646120 73646120) (.lf 82175167 86471855)) (.spT (.lf 73302756 73302756) (.lf 81854796 86071391))) (.spC (.spT (.lf 72970948 72970948) (.lf 81535671 85592393)) (.spT (.lf 72650391 72650391) (.lf 81217794 85195046))))) (.spC (.spC (.spC (.spT (.lf 72340791 72340791) (.lf 80906894 84765668)) (.spT (.lf 72041869 72041869) (.lf 80670325 84331957))) (.spC (.spT (.lf 71753362 71753362) (.lf 80355359 83938288)) (.spT (.lf 71475018 71475018) (.lf 80120173 83585509)))) (.spC (.spC (.spT (.lf 71206596 71206596) (.lf 79884974 83232255)) (.spT (.lf 70947869 70947869) (.lf 79651392 82920812))) (.spC (.spT (.lf 70698620 70698620) (.lf 79379562 82532646)) (.spT (.lf 70458643 70458643) (.lf 79186048 82223024)))))) = true) ∧
    (evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 129243047 137328289) (.lf 183429111 183429111)) (.spT (.lf 128578068 135640977) (.lf 181568520 181568520))) (.spC (.spT (.lf 126992212 134066579) (.lf 179829347 179829347)) (.spT (.lf 126003946 132650215) (.lf 178204925 178204925)))) (.spC (.spC (.spT (.lf 125032717 131249508) (.lf 176689225 176689225)) (.spT (.lf 124302954 129952525) (.lf 175276796 175276796))) (.spC (.spT (.lf 123737438 128966616) (.lf 173962701 173962701)) (.spT (.lf 123014532 127966735) (.lf 172742473 172742473))))) = true) ∧
    (evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 242404330 258423920) (.spT (.lf 229295175 229295175) (.lf 241220715 256530136))) (.lf 350367987 350367987)) (.spT (.spC (.lf 238646123 252490825) (.spT (.lf 225047432 225047432) (.lf 237713912 251092508))) (.lf 343686359 343686359))) (.spC (.spT (.spC (.spT (.lf 223133320 223133320) (.lf 235880738 248556654)) (.spT (.lf 221349623 221349623) (.lf 234501319 246142670))) (.lf 337863453 337863453)) (.spT (.spC (.lf 232221036 243416188) (.spT (.lf 218149135 218149135) (.lf 231767479 242055518))) (.lf 332815182 332815182)))) = true) :=
  ⟨c4_B2b_sub_118, c4_B2b_sub_119, c4_B2b_sub_120, c4_B2b_sub_121⟩
