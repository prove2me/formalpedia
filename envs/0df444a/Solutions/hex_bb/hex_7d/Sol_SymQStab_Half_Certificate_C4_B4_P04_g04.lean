-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P04_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:26:23.738835+00:00
-- url     : https://prove2.me/submissions/9d29f952-d472-4ada-88d0-ab4b3cbbbb16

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_104_p0 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 47669425 47669425) (.lf 50212569 54686464)) (.spT (.lf 47542839 47542839) (.lf 50114593 54490512))) (.spC (.spT (.lf 47418352 47418352) (.lf 49992410 54319437)) (.spT (.lf 47295931 47295931) (.lf 49894816 54173046)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_104_p1 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 47175547 47175547) (.lf 49773819 54003535)) (.spT (.lf 47057170 47057170) (.lf 49676699 53857856))) (.spC (.spT (.lf 46940770 46940770) (.lf 49579769 53688181)) (.spT (.lf 46826319 46826319) (.lf 49483028 53518884)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_104_p2 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46713791 46713791) (.lf 49387125 53375593)) (.spT (.lf 46603157 46603157) (.lf 49290760 53231046))) (.spC (.spT (.lf 46494391 46494391) (.lf 49194582 53086686)) (.spT (.lf 46387469 46387469) (.lf 49098593 52918704)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_104_p3 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46282364 46282364) (.lf 49026577 52774648)) (.spT (.lf 46179053 46179053) (.lf 48954795 52655013))) (.spC (.spT (.lf 46077512 46077512) (.lf 48859274 52511637)) (.spT (.lf 45977718 45977718) (.lf 48763938 52368634)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_104_p4 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45879647 45879647) (.lf 48693887 52227954)) (.spT (.lf 45783279 45783279) (.lf 48622593 52085365))) (.spC (.spT (.lf 45688591 45688591) (.lf 48527720 51943148)) (.spT (.lf 45595563 45595563) (.lf 48456703 51824787)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_104_p5 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45504175 45504175) (.lf 48385825 51706564)) (.spT (.lf 45414405 45414405) (.lf 48315017 51564947))) (.spC (.spT (.lf 45326235 45326235) (.lf 48244208 51470490)) (.spT (.lf 45239646 45239646) (.lf 48173607 51329287)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_104_p6 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45154620 45154620) (.lf 48103138 51188305)) (.spT (.lf 45071138 45071138) (.lf 48032743 51094445))) (.spC (.spT (.lf 44989182 44989182) (.lf 47962348 50977143)) (.spT (.lf 44908736 44908736) (.lf 47915556 50860162)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_104_p7 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44829783 44829783) (.lf 47845412 50743362)) (.spT (.lf 44752306 44752306) (.lf 47775360 50649960))) (.spC (.spT (.lf 44676289 44676289) (.lf 47728795 50533480)) (.spT (.lf 44601718 44601718) (.lf 47658948 50417068)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_104 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 47669425 47669425) (.lf 50212569 54686464)) (.spT (.lf 47542839 47542839) (.lf 50114593 54490512))) (.spC (.spT (.lf 47418352 47418352) (.lf 49992410 54319437)) (.spT (.lf 47295931 47295931) (.lf 49894816 54173046)))) (.spC (.spC (.spT (.lf 47175547 47175547) (.lf 49773819 54003535)) (.spT (.lf 47057170 47057170) (.lf 49676699 53857856))) (.spC (.spT (.lf 46940770 46940770) (.lf 49579769 53688181)) (.spT (.lf 46826319 46826319) (.lf 49483028 53518884))))) (.spC (.spC (.spC (.spT (.lf 46713791 46713791) (.lf 49387125 53375593)) (.spT (.lf 46603157 46603157) (.lf 49290760 53231046))) (.spC (.spT (.lf 46494391 46494391) (.lf 49194582 53086686)) (.spT (.lf 46387469 46387469) (.lf 49098593 52918704)))) (.spC (.spC (.spT (.lf 46282364 46282364) (.lf 49026577 52774648)) (.spT (.lf 46179053 46179053) (.lf 48954795 52655013))) (.spC (.spT (.lf 46077512 46077512) (.lf 48859274 52511637)) (.spT (.lf 45977718 45977718) (.lf 48763938 52368634)))))) (.spC (.spC (.spC (.spC (.spT (.lf 45879647 45879647) (.lf 48693887 52227954)) (.spT (.lf 45783279 45783279) (.lf 48622593 52085365))) (.spC (.spT (.lf 45688591 45688591) (.lf 48527720 51943148)) (.spT (.lf 45595563 45595563) (.lf 48456703 51824787)))) (.spC (.spC (.spT (.lf 45504175 45504175) (.lf 48385825 51706564)) (.spT (.lf 45414405 45414405) (.lf 48315017 51564947))) (.spC (.spT (.lf 45326235 45326235) (.lf 48244208 51470490)) (.spT (.lf 45239646 45239646) (.lf 48173607 51329287))))) (.spC (.spC (.spC (.spT (.lf 45154620 45154620) (.lf 48103138 51188305)) (.spT (.lf 45071138 45071138) (.lf 48032743 51094445))) (.spC (.spT (.lf 44989182 44989182) (.lf 47962348 50977143)) (.spT (.lf 44908736 44908736) (.lf 47915556 50860162)))) (.spC (.spC (.spT (.lf 44829783 44829783) (.lf 47845412 50743362)) (.spT (.lf 44752306 44752306) (.lf 47775360 50649960))) (.spC (.spT (.lf 44676289 44676289) (.lf 47728795 50533480)) (.spT (.lf 44601718 44601718) (.lf 47658948 50417068))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B4_sub_104_p0 c4_B4_sub_104_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B4_sub_104_p2 c4_B4_sub_104_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B4_sub_104_p4 c4_B4_sub_104_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B4_sub_104_p6 c4_B4_sub_104_p7)))

private theorem c4_B4_sub_105_p0 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 79621708 79621708) (.lf 85716103 93414918)) (.spT (.lf 79205279 79205279) (.lf 85340704 92830964))) (.spC (.spT (.lf 78802577 78802577) (.lf 85008152 92249525)) (.spT (.lf 78413204 78413204) (.lf 84676737 91752402)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_105_p1 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 78036779 78036779) (.lf 84265592 91177072)) (.spT (.lf 77672944 77672944) (.lf 84019202 90684291))) (.spC (.spT (.lf 77321355 77321355) (.lf 83691161 90191990)) (.spT (.lf 76981687 76981687) (.lf 83446211 89702091)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_105_p2 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 76653628 76653628) (.lf 83204337 89220597)) (.spT (.lf 76336886 76336886) (.lf 82880270 88815513))) (.spC (.spT (.lf 76031179 76031179) (.lf 82637219 88329727)) (.spT (.lf 75736240 75736240) (.lf 82395590 87927012)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_105_p3 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 75451815 75451815) (.lf 82154815 87524672)) (.spT (.lf 75177663 75177663) (.lf 81914362 87083841))) (.spC (.spT (.lf 74913555 74913555) (.lf 81754528 86724098)) (.spT (.lf 74659271 74659271) (.lf 81515480 86325684)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_105 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 79621708 79621708) (.lf 85716103 93414918)) (.spT (.lf 79205279 79205279) (.lf 85340704 92830964))) (.spC (.spT (.lf 78802577 78802577) (.lf 85008152 92249525)) (.spT (.lf 78413204 78413204) (.lf 84676737 91752402)))) (.spC (.spC (.spT (.lf 78036779 78036779) (.lf 84265592 91177072)) (.spT (.lf 77672944 77672944) (.lf 84019202 90684291))) (.spC (.spT (.lf 77321355 77321355) (.lf 83691161 90191990)) (.spT (.lf 76981687 76981687) (.lf 83446211 89702091))))) (.spC (.spC (.spC (.spT (.lf 76653628 76653628) (.lf 83204337 89220597)) (.spT (.lf 76336886 76336886) (.lf 82880270 88815513))) (.spC (.spT (.lf 76031179 76031179) (.lf 82637219 88329727)) (.spT (.lf 75736240 75736240) (.lf 82395590 87927012)))) (.spC (.spC (.spT (.lf 75451815 75451815) (.lf 82154815 87524672)) (.spT (.lf 75177663 75177663) (.lf 81914362 87083841))) (.spC (.spT (.lf 74913555 74913555) (.lf 81754528 86724098)) (.spT (.lf 74659271 74659271) (.lf 81515480 86325684)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B4_sub_105_p0 c4_B4_sub_105_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B4_sub_105_p2 c4_B4_sub_105_p3))

private theorem c4_B4_sub_106_p0 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 133058624 144950329) (.lf 156252329 170585477)) (.spT (.lf 131895976 143050508) (.lf 154887018 168461659))) (.spC (.spT (.lf 130743843 141166888) (.lf 153534054 166356069)) (.spT (.lf 129979259 139518473) (.lf 152636194 164560349)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_106_p1 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 129097233 138064407) (.lf 151600420 162936351)) (.spT (.lf 127754284 136585953) (.lf 150714731 161312588))) (.spC (.spT (.lf 127131567 135824789) (.lf 149980097 159845039)) (.spT (.lf 126389553 134506035) (.lf 149104727 158386089)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_106 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 133058624 144950329) (.lf 156252329 170585477)) (.spT (.lf 131895976 143050508) (.lf 154887018 168461659))) (.spC (.spT (.lf 130743843 141166888) (.lf 153534054 166356069)) (.spT (.lf 129979259 139518473) (.lf 152636194 164560349)))) (.spC (.spC (.spT (.lf 129097233 138064407) (.lf 151600420 162936351)) (.spT (.lf 127754284 136585953) (.lf 150714731 161312588))) (.spC (.spT (.lf 127131567 135824789) (.lf 149980097 159845039)) (.spT (.lf 126389553 134506035) (.lf 149104727 158386089))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B4_sub_106_p0 c4_B4_sub_106_p1)

private theorem c4_B4_sub_107_p0 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 248627217 271971168) (.lf 248627217 271971168)) (.lf 371256345 371256345)) (.spT (.spC (.lf 244779988 265345384) (.lf 244779988 265345384)) (.lf 364176370 364176370))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_107_p1 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 241927987 260299291) (.lf 241927987 260299291)) (.lf 358006312 358006312)) (.spT (.spC (.lf 239109409 255292834) (.lf 239109409 255292834)) (.lf 352657072 352657072))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_107 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 248627217 271971168) (.lf 248627217 271971168)) (.lf 371256345 371256345)) (.spT (.spC (.lf 244779988 265345384) (.lf 244779988 265345384)) (.lf 364176370 364176370))) (.spC (.spT (.spC (.lf 241927987 260299291) (.lf 241927987 260299291)) (.lf 358006312 358006312)) (.spT (.spC (.lf 239109409 255292834) (.lf 239109409 255292834)) (.lf 352657072 352657072)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B4_sub_107_p0 c4_B4_sub_107_p1)

private theorem c4_B4_sub_108_p0 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 432470725 475945323) (.lf 477209076 526275967)) (.spT (.lf 426178717 464643212) (.lf 470266170 514241597))) (.lf 649513147 718551608)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_108_p1 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 419407233 453884162) (.lf 464797626 502905786)) (.spT (.lf 416305851 446303789) (.lf 459371973 492958755))) (.lf 634466510 687009587)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_108 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 432470725 475945323) (.lf 477209076 526275967)) (.spT (.lf 426178717 464643212) (.lf 470266170 514241597))) (.lf 649513147 718551608)) (.spT (.spC (.spT (.lf 419407233 453884162) (.lf 464797626 502905786)) (.spT (.lf 416305851 446303789) (.lf 459371973 492958755))) (.lf 634466510 687009587))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B4_sub_108_p0 c4_B4_sub_108_p1)

theorem c4_B4_sub_109 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 823669279 914750587) (.lf 906921873 1012173835)) (.spT (.lf 804478145 874863198) (.lf 887700022 968487810))) (.spC (.lf 1217772209 1358749631) (.lf 1217772209 1358749631))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_110 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1522680223 1711867290) (.lf 1802488981 2050240673)) (.spT (.spC (.lf 2062476505 2368827532) (.lf 2062476505 2368827532)) (.spC (.spT (.lf 2322523353 2731634828) (.lf 2379146457 2805035148)) (.lf 2305746137 2666623116)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_bot_s2_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 47669425 47669425) (.lf 50212569 54686464)) (.spT (.lf 47542839 47542839) (.lf 50114593 54490512))) (.spC (.spT (.lf 47418352 47418352) (.lf 49992410 54319437)) (.spT (.lf 47295931 47295931) (.lf 49894816 54173046)))) (.spC (.spC (.spT (.lf 47175547 47175547) (.lf 49773819 54003535)) (.spT (.lf 47057170 47057170) (.lf 49676699 53857856))) (.spC (.spT (.lf 46940770 46940770) (.lf 49579769 53688181)) (.spT (.lf 46826319 46826319) (.lf 49483028 53518884))))) (.spC (.spC (.spC (.spT (.lf 46713791 46713791) (.lf 49387125 53375593)) (.spT (.lf 46603157 46603157) (.lf 49290760 53231046))) (.spC (.spT (.lf 46494391 46494391) (.lf 49194582 53086686)) (.spT (.lf 46387469 46387469) (.lf 49098593 52918704)))) (.spC (.spC (.spT (.lf 46282364 46282364) (.lf 49026577 52774648)) (.spT (.lf 46179053 46179053) (.lf 48954795 52655013))) (.spC (.spT (.lf 46077512 46077512) (.lf 48859274 52511637)) (.spT (.lf 45977718 45977718) (.lf 48763938 52368634)))))) (.spC (.spC (.spC (.spC (.spT (.lf 45879647 45879647) (.lf 48693887 52227954)) (.spT (.lf 45783279 45783279) (.lf 48622593 52085365))) (.spC (.spT (.lf 45688591 45688591) (.lf 48527720 51943148)) (.spT (.lf 45595563 45595563) (.lf 48456703 51824787)))) (.spC (.spC (.spT (.lf 45504175 45504175) (.lf 48385825 51706564)) (.spT (.lf 45414405 45414405) (.lf 48315017 51564947))) (.spC (.spT (.lf 45326235 45326235) (.lf 48244208 51470490)) (.spT (.lf 45239646 45239646) (.lf 48173607 51329287))))) (.spC (.spC (.spC (.spT (.lf 45154620 45154620) (.lf 48103138 51188305)) (.spT (.lf 45071138 45071138) (.lf 48032743 51094445))) (.spC (.spT (.lf 44989182 44989182) (.lf 47962348 50977143)) (.spT (.lf 44908736 44908736) (.lf 47915556 50860162)))) (.spC (.spC (.spT (.lf 44829783 44829783) (.lf 47845412 50743362)) (.spT (.lf 44752306 44752306) (.lf 47775360 50649960))) (.spC (.spT (.lf 44676289 44676289) (.lf 47728795 50533480)) (.spT (.lf 44601718 44601718) (.lf 47658948 50417068))))))) = true) ∧
    (evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 79621708 79621708) (.lf 85716103 93414918)) (.spT (.lf 79205279 79205279) (.lf 85340704 92830964))) (.spC (.spT (.lf 78802577 78802577) (.lf 85008152 92249525)) (.spT (.lf 78413204 78413204) (.lf 84676737 91752402)))) (.spC (.spC (.spT (.lf 78036779 78036779) (.lf 84265592 91177072)) (.spT (.lf 77672944 77672944) (.lf 84019202 90684291))) (.spC (.spT (.lf 77321355 77321355) (.lf 83691161 90191990)) (.spT (.lf 76981687 76981687) (.lf 83446211 89702091))))) (.spC (.spC (.spC (.spT (.lf 76653628 76653628) (.lf 83204337 89220597)) (.spT (.lf 76336886 76336886) (.lf 82880270 88815513))) (.spC (.spT (.lf 76031179 76031179) (.lf 82637219 88329727)) (.spT (.lf 75736240 75736240) (.lf 82395590 87927012)))) (.spC (.spC (.spT (.lf 75451815 75451815) (.lf 82154815 87524672)) (.spT (.lf 75177663 75177663) (.lf 81914362 87083841))) (.spC (.spT (.lf 74913555 74913555) (.lf 81754528 86724098)) (.spT (.lf 74659271 74659271) (.lf 81515480 86325684)))))) = true) ∧
    (evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 133058624 144950329) (.lf 156252329 170585477)) (.spT (.lf 131895976 143050508) (.lf 154887018 168461659))) (.spC (.spT (.lf 130743843 141166888) (.lf 153534054 166356069)) (.spT (.lf 129979259 139518473) (.lf 152636194 164560349)))) (.spC (.spC (.spT (.lf 129097233 138064407) (.lf 151600420 162936351)) (.spT (.lf 127754284 136585953) (.lf 150714731 161312588))) (.spC (.spT (.lf 127131567 135824789) (.lf 149980097 159845039)) (.spT (.lf 126389553 134506035) (.lf 149104727 158386089))))) = true) ∧
    (evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 248627217 271971168) (.lf 248627217 271971168)) (.lf 371256345 371256345)) (.spT (.spC (.lf 244779988 265345384) (.lf 244779988 265345384)) (.lf 364176370 364176370))) (.spC (.spT (.spC (.lf 241927987 260299291) (.lf 241927987 260299291)) (.lf 358006312 358006312)) (.spT (.spC (.lf 239109409 255292834) (.lf 239109409 255292834)) (.lf 352657072 352657072)))) = true) ∧
    (evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 432470725 475945323) (.lf 477209076 526275967)) (.spT (.lf 426178717 464643212) (.lf 470266170 514241597))) (.lf 649513147 718551608)) (.spT (.spC (.spT (.lf 419407233 453884162) (.lf 464797626 502905786)) (.spT (.lf 416305851 446303789) (.lf 459371973 492958755))) (.lf 634466510 687009587))) = true) ∧
    (evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 823669279 914750587) (.lf 906921873 1012173835)) (.spT (.lf 804478145 874863198) (.lf 887700022 968487810))) (.spC (.lf 1217772209 1358749631) (.lf 1217772209 1358749631))) = true) ∧
    (evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1522680223 1711867290) (.lf 1802488981 2050240673)) (.spT (.spC (.lf 2062476505 2368827532) (.lf 2062476505 2368827532)) (.spC (.spT (.lf 2322523353 2731634828) (.lf 2379146457 2805035148)) (.lf 2305746137 2666623116)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true) :=
  ⟨c4_B4_sub_104, c4_B4_sub_105, c4_B4_sub_106, c4_B4_sub_107, c4_B4_sub_108, c4_B4_sub_109, c4_B4_sub_110, c4_B4_bot_s2_1⟩
