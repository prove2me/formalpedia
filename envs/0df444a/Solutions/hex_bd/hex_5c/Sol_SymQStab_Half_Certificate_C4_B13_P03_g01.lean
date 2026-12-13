-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P03_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:27:03.35832+00:00
-- url     : https://prove2.me/submissions/c38b90ec-aab8-4236-b973-1e87b9ccce8a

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
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

private theorem c4_B13_sub_91_p0 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39793679 48230710) (.lf 45076026 54745604)) (.spT (.lf 39716033 48023539) (.lf 44988073 54525721))) (.spC (.spT (.lf 39657969 47857567) (.lf 44922301 54350244)) (.spT (.lf 39599904 47735444) (.lf 44856529 54131003)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_91_p1 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39522824 47486297) (.lf 44769216 53956848)) (.spT (.lf 39484227 47361371) (.lf 44725497 53738248))) (.spC (.spT (.lf 39426502 47196240) (.lf 44660108 53563794)) (.spT (.lf 39368776 47031194) (.lf 44594720 53389426)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_91_p2 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39242864 46905627) (.lf 44550658 53170563)) (.spT (.lf 39185436 46740939) (.lf 44485461 52996707))) (.spC (.spT (.lf 39214840 46576409) (.lf 44420350 52823021)) (.spT (.lf 39089871 46408992) (.lf 44376971 52649504)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_91_p3 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39032759 46245184) (.lf 44312134 52476578)) (.spT (.lf 38994660 46078256) (.lf 44268882 52303568))) (.spC (.spT (.lf 38956597 45911492) (.lf 44225672 52130727)) (.spT (.lf 38985812 45834177) (.lf 44160919 51958055)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_91_p4 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38948904 45754925) (.lf 44119112 51786835)) (.spT (.lf 38910886 45610088) (.lf 44076048 51636111))) (.spC (.spT (.lf 38872952 45444053) (.lf 44033079 51464201)) (.spT (.lf 38834991 45299429) (.lf 43990078 51313697)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_91_p5 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38797149 45133861) (.lf 43947213 51142269)) (.spT (.lf 38759280 44989589) (.lf 43904317 50992132))) (.spC (.spT (.lf 38721438 44845344) (.lf 43861452 50842027)) (.spT (.lf 38683624 44701283) (.lf 43818618 50692110)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_91_p6 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38664569 44554397) (.lf 43797034 50542273)) (.spT (.lf 38645699 44429071) (.lf 43775659 50414024))) (.spC (.spT (.lf 38607996 44285474) (.lf 43732951 50264588)) (.spT (.lf 38570292 44141835) (.lf 43690243 50115110)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_91_p7 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38551514 44017160) (.lf 43668972 49987527)) (.spT (.lf 38447450 43956137) (.lf 43647660 49838341))) (.spC (.spT (.lf 38409941 43834189) (.lf 43605077 49710654)) (.spT (.lf 38457514 43690887) (.lf 43562494 49561613)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_91 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39793679 48230710) (.lf 45076026 54745604)) (.spT (.lf 39716033 48023539) (.lf 44988073 54525721))) (.spC (.spT (.lf 39657969 47857567) (.lf 44922301 54350244)) (.spT (.lf 39599904 47735444) (.lf 44856529 54131003)))) (.spC (.spC (.spT (.lf 39522824 47486297) (.lf 44769216 53956848)) (.spT (.lf 39484227 47361371) (.lf 44725497 53738248))) (.spC (.spT (.lf 39426502 47196240) (.lf 44660108 53563794)) (.spT (.lf 39368776 47031194) (.lf 44594720 53389426))))) (.spC (.spC (.spC (.spT (.lf 39242864 46905627) (.lf 44550658 53170563)) (.spT (.lf 39185436 46740939) (.lf 44485461 52996707))) (.spC (.spT (.lf 39214840 46576409) (.lf 44420350 52823021)) (.spT (.lf 39089871 46408992) (.lf 44376971 52649504)))) (.spC (.spC (.spT (.lf 39032759 46245184) (.lf 44312134 52476578)) (.spT (.lf 38994660 46078256) (.lf 44268882 52303568))) (.spC (.spT (.lf 38956597 45911492) (.lf 44225672 52130727)) (.spT (.lf 38985812 45834177) (.lf 44160919 51958055)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38948904 45754925) (.lf 44119112 51786835)) (.spT (.lf 38910886 45610088) (.lf 44076048 51636111))) (.spC (.spT (.lf 38872952 45444053) (.lf 44033079 51464201)) (.spT (.lf 38834991 45299429) (.lf 43990078 51313697)))) (.spC (.spC (.spT (.lf 38797149 45133861) (.lf 43947213 51142269)) (.spT (.lf 38759280 44989589) (.lf 43904317 50992132))) (.spC (.spT (.lf 38721438 44845344) (.lf 43861452 50842027)) (.spT (.lf 38683624 44701283) (.lf 43818618 50692110))))) (.spC (.spC (.spC (.spT (.lf 38664569 44554397) (.lf 43797034 50542273)) (.spT (.lf 38645699 44429071) (.lf 43775659 50414024))) (.spC (.spT (.lf 38607996 44285474) (.lf 43732951 50264588)) (.spT (.lf 38570292 44141835) (.lf 43690243 50115110)))) (.spC (.spC (.spT (.lf 38551514 44017160) (.lf 43668972 49987527)) (.spT (.lf 38447450 43956137) (.lf 43647660 49838341))) (.spC (.spT (.lf 38409941 43834189) (.lf 43605077 49710654)) (.spT (.lf 38457514 43690887) (.lf 43562494 49561613))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B13_sub_91_p0 c4_B13_sub_91_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B13_sub_91_p2 c4_B13_sub_91_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B13_sub_91_p4 c4_B13_sub_91_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B13_sub_91_p6 c4_B13_sub_91_p7)))

private theorem c4_B13_sub_92_p0 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66381789 80520492) (.lf 76894743 93436406)) (.spT (.lf 66187501 79958141) (.lf 76669685 92836252))) (.spC (.spT (.lf 65759071 79234757) (.lf 76519646 92087666)) (.spT (.lf 65534965 78943128) (.lf 76258868 91454349)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_92_p1 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65375010 78340035) (.lf 76072738 90820718)) (.spT (.lf 65183668 77708608) (.lf 75850087 90152763))) (.spC (.spT (.lf 65056728 77141344) (.lf 75702375 89561264)) (.spT (.lf 64929788 76648586) (.lf 75554663 89044273)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_92_p2 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64741640 76099448) (.lf 75335726 88459216)) (.spT (.lf 64615314 75535579) (.lf 75188729 87871230))) (.spC (.spT (.lf 64488989 75045136) (.lf 75041733 87356670)) (.spT (.lf 64718919 74837513) (.lf 74968521 86844190)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_92_p3 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64593068 74349514) (.lf 74822740 86332843)) (.spT (.lf 64321180 73861912) (.lf 74676744 85821859))) (.spC (.spT (.lf 64372599 73550763) (.lf 74567354 85347551)) (.spT (.lf 64278349 73094938) (.lf 74458178 84874454)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_92 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 66381789 80520492) (.lf 76894743 93436406)) (.spT (.lf 66187501 79958141) (.lf 76669685 92836252))) (.spC (.spT (.lf 65759071 79234757) (.lf 76519646 92087666)) (.spT (.lf 65534965 78943128) (.lf 76258868 91454349)))) (.spC (.spC (.spT (.lf 65375010 78340035) (.lf 76072738 90820718)) (.spT (.lf 65183668 77708608) (.lf 75850087 90152763))) (.spC (.spT (.lf 65056728 77141344) (.lf 75702375 89561264)) (.spT (.lf 64929788 76648586) (.lf 75554663 89044273))))) (.spC (.spC (.spC (.spT (.lf 64741640 76099448) (.lf 75335726 88459216)) (.spT (.lf 64615314 75535579) (.lf 75188729 87871230))) (.spC (.spT (.lf 64488989 75045136) (.lf 75041733 87356670)) (.spT (.lf 64718919 74837513) (.lf 74968521 86844190)))) (.spC (.spC (.spT (.lf 64593068 74349514) (.lf 74822740 86332843)) (.spT (.lf 64321180 73861912) (.lf 74676744 85821859))) (.spC (.spT (.lf 64372599 73550763) (.lf 74567354 85347551)) (.spT (.lf 64278349 73094938) (.lf 74458178 84874454)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B13_sub_92_p0 c4_B13_sub_92_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B13_sub_92_p2 c4_B13_sub_92_p3))

private theorem c4_B13_sub_93_p0 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 119353814 144495788) (.lf 140158607 170228033)) (.spT (.lf 118385047 142463987) (.lf 139340561 167773894))) (.spC (.spT (.lf 118077811 140546960) (.lf 138660182 165462462)) (.spT (.lf 117021162 138495896) (.lf 138052616 163302225)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_93_p1 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 116511007 137062197) (.lf 137450774 161223466)) (.spT (.lf 116591597 135213862) (.lf 136914903 159280935))) (.spC (.spT (.lf 115718086 133417152) (.lf 136515346 157413990)) (.spT (.lf 115379399 132154489) (.lf 136115789 155549390)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_93 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 119353814 144495788) (.lf 140158607 170228033)) (.spT (.lf 118385047 142463987) (.lf 139340561 167773894))) (.spC (.spT (.lf 118077811 140546960) (.lf 138660182 165462462)) (.spT (.lf 117021162 138495896) (.lf 138052616 163302225)))) (.spC (.spC (.spT (.lf 116511007 137062197) (.lf 137450774 161223466)) (.spT (.lf 116591597 135213862) (.lf 136914903 159280935))) (.spC (.spT (.lf 115718086 133417152) (.lf 136515346 157413990)) (.spT (.lf 115379399 132154489) (.lf 136115789 155549390))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B13_sub_93_p0 c4_B13_sub_93_p1)

private theorem c4_B13_sub_94_p0 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 223565495 270908703) (.lf 223565495 270908703)) (.lf 264966513 321624950)) (.spT (.spC (.lf 221097125 263367804) (.lf 221097125 263367804)) (.lf 262649021 313127481))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_94_p1 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 219460157 256716234) (.lf 219460157 256716234)) (.lf 300741696 352222043)) (.spT (.spC (.lf 218179261 250920576) (.lf 217540064 249216050)) (.lf 298986394 343848779))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_94 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 223565495 270908703) (.lf 223565495 270908703)) (.lf 264966513 321624950)) (.spT (.spC (.lf 221097125 263367804) (.lf 221097125 263367804)) (.lf 262649021 313127481))) (.spC (.spT (.spC (.lf 219460157 256716234) (.lf 219460157 256716234)) (.lf 300741696 352222043)) (.spT (.spC (.lf 218179261 250920576) (.lf 217540064 249216050)) (.lf 298986394 343848779)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B13_sub_94_p0 c4_B13_sub_94_p1)

private theorem c4_B13_sub_95_p0 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.lf 426250139 515028650) (.spT (.lf 384968864 460455514) (.lf 424793229 508576622))) (.lf 586837400 711301970)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_95_p1 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 381797385 448297592) (.lf 421293667 495199426)) (.spT (.lf 378750959 437506232) (.lf 418834754 484134320))) (.lf 577756744 674480830)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_95 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 426250139 515028650) (.spT (.lf 384968864 460455514) (.lf 424793229 508576622))) (.lf 586837400 711301970)) (.spT (.spC (.spT (.lf 381797385 448297592) (.lf 421293667 495199426)) (.spT (.lf 378750959 437506232) (.lf 418834754 484134320))) (.lf 577756744 674480830))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B13_sub_95_p0 c4_B13_sub_95_p1)

theorem c4_B13_sub_96 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 742267948 904184193) (.lf 819054288 1000167117)) (.spT (.lf 732188655 859378197) (.lf 807932309 949323786))) (.spC (.lf 1108455072 1336547345) (.lf 1101960218 1302990600))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_97 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1389753875 1683018743) (.lf 1389753875 1683018743)) (.lf 1646232057 2011072233)) (.spT (.lf 1902710240 2331263283) (.spC (.lf 2130720972 2630035966) (.lf 2130720972 2630035966)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_bot_s2_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39793679 48230710) (.lf 45076026 54745604)) (.spT (.lf 39716033 48023539) (.lf 44988073 54525721))) (.spC (.spT (.lf 39657969 47857567) (.lf 44922301 54350244)) (.spT (.lf 39599904 47735444) (.lf 44856529 54131003)))) (.spC (.spC (.spT (.lf 39522824 47486297) (.lf 44769216 53956848)) (.spT (.lf 39484227 47361371) (.lf 44725497 53738248))) (.spC (.spT (.lf 39426502 47196240) (.lf 44660108 53563794)) (.spT (.lf 39368776 47031194) (.lf 44594720 53389426))))) (.spC (.spC (.spC (.spT (.lf 39242864 46905627) (.lf 44550658 53170563)) (.spT (.lf 39185436 46740939) (.lf 44485461 52996707))) (.spC (.spT (.lf 39214840 46576409) (.lf 44420350 52823021)) (.spT (.lf 39089871 46408992) (.lf 44376971 52649504)))) (.spC (.spC (.spT (.lf 39032759 46245184) (.lf 44312134 52476578)) (.spT (.lf 38994660 46078256) (.lf 44268882 52303568))) (.spC (.spT (.lf 38956597 45911492) (.lf 44225672 52130727)) (.spT (.lf 38985812 45834177) (.lf 44160919 51958055)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38948904 45754925) (.lf 44119112 51786835)) (.spT (.lf 38910886 45610088) (.lf 44076048 51636111))) (.spC (.spT (.lf 38872952 45444053) (.lf 44033079 51464201)) (.spT (.lf 38834991 45299429) (.lf 43990078 51313697)))) (.spC (.spC (.spT (.lf 38797149 45133861) (.lf 43947213 51142269)) (.spT (.lf 38759280 44989589) (.lf 43904317 50992132))) (.spC (.spT (.lf 38721438 44845344) (.lf 43861452 50842027)) (.spT (.lf 38683624 44701283) (.lf 43818618 50692110))))) (.spC (.spC (.spC (.spT (.lf 38664569 44554397) (.lf 43797034 50542273)) (.spT (.lf 38645699 44429071) (.lf 43775659 50414024))) (.spC (.spT (.lf 38607996 44285474) (.lf 43732951 50264588)) (.spT (.lf 38570292 44141835) (.lf 43690243 50115110)))) (.spC (.spC (.spT (.lf 38551514 44017160) (.lf 43668972 49987527)) (.spT (.lf 38447450 43956137) (.lf 43647660 49838341))) (.spC (.spT (.lf 38409941 43834189) (.lf 43605077 49710654)) (.spT (.lf 38457514 43690887) (.lf 43562494 49561613))))))) = true) ∧
    (evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 66381789 80520492) (.lf 76894743 93436406)) (.spT (.lf 66187501 79958141) (.lf 76669685 92836252))) (.spC (.spT (.lf 65759071 79234757) (.lf 76519646 92087666)) (.spT (.lf 65534965 78943128) (.lf 76258868 91454349)))) (.spC (.spC (.spT (.lf 65375010 78340035) (.lf 76072738 90820718)) (.spT (.lf 65183668 77708608) (.lf 75850087 90152763))) (.spC (.spT (.lf 65056728 77141344) (.lf 75702375 89561264)) (.spT (.lf 64929788 76648586) (.lf 75554663 89044273))))) (.spC (.spC (.spC (.spT (.lf 64741640 76099448) (.lf 75335726 88459216)) (.spT (.lf 64615314 75535579) (.lf 75188729 87871230))) (.spC (.spT (.lf 64488989 75045136) (.lf 75041733 87356670)) (.spT (.lf 64718919 74837513) (.lf 74968521 86844190)))) (.spC (.spC (.spT (.lf 64593068 74349514) (.lf 74822740 86332843)) (.spT (.lf 64321180 73861912) (.lf 74676744 85821859))) (.spC (.spT (.lf 64372599 73550763) (.lf 74567354 85347551)) (.spT (.lf 64278349 73094938) (.lf 74458178 84874454)))))) = true) ∧
    (evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 119353814 144495788) (.lf 140158607 170228033)) (.spT (.lf 118385047 142463987) (.lf 139340561 167773894))) (.spC (.spT (.lf 118077811 140546960) (.lf 138660182 165462462)) (.spT (.lf 117021162 138495896) (.lf 138052616 163302225)))) (.spC (.spC (.spT (.lf 116511007 137062197) (.lf 137450774 161223466)) (.spT (.lf 116591597 135213862) (.lf 136914903 159280935))) (.spC (.spT (.lf 115718086 133417152) (.lf 136515346 157413990)) (.spT (.lf 115379399 132154489) (.lf 136115789 155549390))))) = true) ∧
    (evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 223565495 270908703) (.lf 223565495 270908703)) (.lf 264966513 321624950)) (.spT (.spC (.lf 221097125 263367804) (.lf 221097125 263367804)) (.lf 262649021 313127481))) (.spC (.spT (.spC (.lf 219460157 256716234) (.lf 219460157 256716234)) (.lf 300741696 352222043)) (.spT (.spC (.lf 218179261 250920576) (.lf 217540064 249216050)) (.lf 298986394 343848779)))) = true) ∧
    (evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 426250139 515028650) (.spT (.lf 384968864 460455514) (.lf 424793229 508576622))) (.lf 586837400 711301970)) (.spT (.spC (.spT (.lf 381797385 448297592) (.lf 421293667 495199426)) (.spT (.lf 378750959 437506232) (.lf 418834754 484134320))) (.lf 577756744 674480830))) = true) ∧
    (evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 742267948 904184193) (.lf 819054288 1000167117)) (.spT (.lf 732188655 859378197) (.lf 807932309 949323786))) (.spC (.lf 1108455072 1336547345) (.lf 1101960218 1302990600))) = true) ∧
    (evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1389753875 1683018743) (.lf 1389753875 1683018743)) (.lf 1646232057 2011072233)) (.spT (.lf 1902710240 2331263283) (.spC (.lf 2130720972 2630035966) (.lf 2130720972 2630035966)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true) :=
  ⟨c4_B13_sub_91, c4_B13_sub_92, c4_B13_sub_93, c4_B13_sub_94, c4_B13_sub_95, c4_B13_sub_96, c4_B13_sub_97, c4_B13_bot_s2_1⟩
