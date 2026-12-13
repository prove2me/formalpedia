-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P02_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:33:02.579209+00:00
-- url     : https://prove2.me/submissions/514b36fd-3aa4-4d39-9f18-a03092a341fa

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

private theorem c4_B3_sub_49_p0 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38659828 38659828) (.lf 39776155 48035931)) (.spT (.lf 38626926 38626926) (.lf 39776155 47997087))) (.spC (.spT (.lf 38595509 38595509) (.lf 39756733 47958234)) (.spT (.lf 38565530 38565530) (.lf 39756733 47919409)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_49_p1 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38536946 38536946) (.lf 39756752 47900063)) (.spT (.lf 38509714 38509714) (.lf 39756752 47861238))) (.spC (.spT (.lf 38483793 38483793) (.lf 39756752 47841844)) (.spT (.lf 38459143 38459143) (.lf 39737349 47803038)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_49_p2 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38435727 38435727) (.lf 39737340 47783654)) (.spT (.lf 38413508 38413508) (.lf 39737340 47744848))) (.spC (.spT (.lf 38392452 38392452) (.lf 39737330 47725445)) (.spT (.lf 38372525 38372525) (.lf 39737330 47706033)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_49_p3 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38353695 38353695) (.lf 39756752 47686611)) (.spT (.lf 38335930 38335930) (.lf 39756752 47667198))) (.spC (.spT (.lf 38319201 38319201) (.lf 39756752 47647786)) (.spT (.lf 38303478 38303478) (.lf 39756752 47628373)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_49_p4 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38288734 38288734) (.lf 39776089 47609169)) (.spT (.lf 38274941 38274941) (.lf 39776089 47589747))) (.spC (.spT (.lf 38262075 38262075) (.lf 39776089 47589747)) (.spT (.lf 38250109 38250109) (.lf 39795511 47570325)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_49_p5 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38239021 38239021) (.lf 39795511 47550884)) (.spT (.lf 38228786 38228786) (.lf 39814942 47550884))) (.spC (.spT (.lf 38219382 38219382) (.lf 39814952 47531444)) (.spT (.lf 38210787 38210787) (.lf 39834393 47531444)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_49_p6 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38202981 38202981) (.lf 39834307 47512031)) (.spT (.lf 38195944 38195944) (.lf 39853767 47512031))) (.spC (.spT (.lf 38189654 38189654) (.lf 39873227 47512041)) (.spT (.lf 38184095 38184095) (.lf 39873227 47492571)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_49_p7 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38179247 38179247) (.lf 39892716 47492552)) (.spT (.lf 38175093 38175093) (.lf 39912194 47492552))) (.spC (.spT (.lf 38171615 38171615) (.lf 39931692 47492552)) (.spT (.lf 38168797 38168797) (.lf 39931692 47473054)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_49 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38659828 38659828) (.lf 39776155 48035931)) (.spT (.lf 38626926 38626926) (.lf 39776155 47997087))) (.spC (.spT (.lf 38595509 38595509) (.lf 39756733 47958234)) (.spT (.lf 38565530 38565530) (.lf 39756733 47919409)))) (.spC (.spC (.spT (.lf 38536946 38536946) (.lf 39756752 47900063)) (.spT (.lf 38509714 38509714) (.lf 39756752 47861238))) (.spC (.spT (.lf 38483793 38483793) (.lf 39756752 47841844)) (.spT (.lf 38459143 38459143) (.lf 39737349 47803038))))) (.spC (.spC (.spC (.spT (.lf 38435727 38435727) (.lf 39737340 47783654)) (.spT (.lf 38413508 38413508) (.lf 39737340 47744848))) (.spC (.spT (.lf 38392452 38392452) (.lf 39737330 47725445)) (.spT (.lf 38372525 38372525) (.lf 39737330 47706033)))) (.spC (.spC (.spT (.lf 38353695 38353695) (.lf 39756752 47686611)) (.spT (.lf 38335930 38335930) (.lf 39756752 47667198))) (.spC (.spT (.lf 38319201 38319201) (.lf 39756752 47647786)) (.spT (.lf 38303478 38303478) (.lf 39756752 47628373)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38288734 38288734) (.lf 39776089 47609169)) (.spT (.lf 38274941 38274941) (.lf 39776089 47589747))) (.spC (.spT (.lf 38262075 38262075) (.lf 39776089 47589747)) (.spT (.lf 38250109 38250109) (.lf 39795511 47570325)))) (.spC (.spC (.spT (.lf 38239021 38239021) (.lf 39795511 47550884)) (.spT (.lf 38228786 38228786) (.lf 39814942 47550884))) (.spC (.spT (.lf 38219382 38219382) (.lf 39814952 47531444)) (.spT (.lf 38210787 38210787) (.lf 39834393 47531444))))) (.spC (.spC (.spC (.spT (.lf 38202981 38202981) (.lf 39834307 47512031)) (.spT (.lf 38195944 38195944) (.lf 39853767 47512031))) (.spC (.spT (.lf 38189654 38189654) (.lf 39873227 47512041)) (.spT (.lf 38184095 38184095) (.lf 39873227 47492571)))) (.spC (.spC (.spT (.lf 38179247 38179247) (.lf 39892716 47492552)) (.spT (.lf 38175093 38175093) (.lf 39912194 47492552))) (.spC (.spT (.lf 38171615 38171615) (.lf 39931692 47492552)) (.spT (.lf 38168797 38168797) (.lf 39931692 47473054))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) c4_B3_sub_49_p0 c4_B3_sub_49_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) c4_B3_sub_49_p2 c4_B3_sub_49_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) c4_B3_sub_49_p4 c4_B3_sub_49_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) c4_B3_sub_49_p6 c4_B3_sub_49_p7)))

private theorem c4_B3_sub_50_p0 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66962449 66962449) (.lf 68664426 85162101)) (.spT (.lf 66855663 66855663) (.lf 68664426 85027991))) (.spC (.spT (.lf 66765959 66765959) (.lf 68664410 84893897)) (.spT (.lf 66691796 66691796) (.lf 68697954 84826809)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_50_p1 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66631809 66631809) (.lf 68765075 84759623)) (.spT (.lf 66584781 66584781) (.lf 68798651 84692470))) (.spC (.spT (.lf 66549624 66549624) (.lf 68865854 84658893)) (.spT (.lf 66525368 66525368) (.lf 68933106 84625267)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_50_p2 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66511137 66511137) (.lf 68999293 84591148)) (.spT (.lf 66506147 66506147) (.lf 69100415 84591148))) (.spC (.spT (.lf 66509688 66509688) (.lf 69167929 84591148)) (.spT (.lf 66521117 66521117) (.lf 69269348 84591148)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_50_p3 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66539853 66539853) (.lf 69370834 84624905)) (.spT (.lf 66565368 66565368) (.lf 69472502 84624905))) (.spC (.spT (.lf 66597180 66597180) (.lf 69574401 84658811)) (.spT (.lf 66634851 66634851) (.lf 69676416 84692816)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_50_p4 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66677980 66677980) (.lf 69809017 84755673)) (.spT (.lf 66726199 66726199) (.lf 69945496 84823912))) (.spC (.spT (.lf 66779173 66779173) (.lf 70048089 84858115)) (.spT (.lf 66836592 66836592) (.lf 70185035 84926589)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_50_p5 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66898173 66898173) (.lf 70322016 84994962)) (.spT (.lf 66963653 66963653) (.lf 70459498 85063703))) (.spC (.spT (.lf 67032791 67032791) (.lf 70597216 85132528)) (.spT (.lf 67105364 67105364) (.lf 70700680 85235992)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_50_p6 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67181166 67181166) (.lf 70872703 85304694)) (.spT (.lf 67260007 67260007) (.lf 71011262 85408613))) (.spC (.spT (.lf 67341708 67341708) (.lf 71149820 85477892)) (.spT (.lf 67426107 67426107) (.lf 71288989 85582268)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_50_p7 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67513049 67513049) (.lf 71463702 85687124)) (.spT (.lf 67602394 67602394) (.lf 71603416 85791909))) (.spC (.spT (.lf 67694008 67694008) (.lf 71743403 85861903)) (.spT (.lf 67787769 67787769) (.lf 71883664 85967098)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_50 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 66962449 66962449) (.lf 68664426 85162101)) (.spT (.lf 66855663 66855663) (.lf 68664426 85027991))) (.spC (.spT (.lf 66765959 66765959) (.lf 68664410 84893897)) (.spT (.lf 66691796 66691796) (.lf 68697954 84826809)))) (.spC (.spC (.spT (.lf 66631809 66631809) (.lf 68765075 84759623)) (.spT (.lf 66584781 66584781) (.lf 68798651 84692470))) (.spC (.spT (.lf 66549624 66549624) (.lf 68865854 84658893)) (.spT (.lf 66525368 66525368) (.lf 68933106 84625267))))) (.spC (.spC (.spC (.spT (.lf 66511137 66511137) (.lf 68999293 84591148)) (.spT (.lf 66506147 66506147) (.lf 69100415 84591148))) (.spC (.spT (.lf 66509688 66509688) (.lf 69167929 84591148)) (.spT (.lf 66521117 66521117) (.lf 69269348 84591148)))) (.spC (.spC (.spT (.lf 66539853 66539853) (.lf 69370834 84624905)) (.spT (.lf 66565368 66565368) (.lf 69472502 84624905))) (.spC (.spT (.lf 66597180 66597180) (.lf 69574401 84658811)) (.spT (.lf 66634851 66634851) (.lf 69676416 84692816)))))) (.spC (.spC (.spC (.spC (.spT (.lf 66677980 66677980) (.lf 69809017 84755673)) (.spT (.lf 66726199 66726199) (.lf 69945496 84823912))) (.spC (.spT (.lf 66779173 66779173) (.lf 70048089 84858115)) (.spT (.lf 66836592 66836592) (.lf 70185035 84926589)))) (.spC (.spC (.spT (.lf 66898173 66898173) (.lf 70322016 84994962)) (.spT (.lf 66963653 66963653) (.lf 70459498 85063703))) (.spC (.spT (.lf 67032791 67032791) (.lf 70597216 85132528)) (.spT (.lf 67105364 67105364) (.lf 70700680 85235992))))) (.spC (.spC (.spC (.spT (.lf 67181166 67181166) (.lf 70872703 85304694)) (.spT (.lf 67260007 67260007) (.lf 71011262 85408613))) (.spC (.spT (.lf 67341708 67341708) (.lf 71149820 85477892)) (.spT (.lf 67426107 67426107) (.lf 71288989 85582268)))) (.spC (.spC (.spT (.lf 67513049 67513049) (.lf 71463702 85687124)) (.spT (.lf 67602394 67602394) (.lf 71603416 85791909))) (.spC (.spT (.lf 67694008 67694008) (.lf 71743403 85861903)) (.spT (.lf 67787769 67787769) (.lf 71883664 85967098))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) c4_B3_sub_50_p0 c4_B3_sub_50_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) c4_B3_sub_50_p2 c4_B3_sub_50_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) c4_B3_sub_50_p4 c4_B3_sub_50_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B3_sub_50_p6 c4_B3_sub_50_p7)))

private theorem c4_B3_sub_51_p0 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 105304969 131380600) (.lf 123660881 155050066)) (.spT (.lf 105820160 131627797) (.lf 124265876 155413063))) (.spC (.spT (.lf 106442032 131852442) (.lf 124996148 155777486)) (.spT (.lf 107067549 132201545) (.lf 125730699 156267186)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_51_p1 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 107202816 132552024) (.lf 126469682 156759111)) (.spT (.lf 107832803 132905242) (.lf 127212893 157254585))) (.spC (.spT (.lf 108466504 133385141) (.lf 127960484 157877578)) (.spT (.lf 109103917 133742524) (.lf 128712455 158378892)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_51_p2 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 109853371 134196247) (.lf 129596604 159001847)) (.spT (.lf 110444558 134633384) (.lf 130294041 159572478))) (.spC (.spT (.lf 111147352 135175614) (.lf 131123144 160273403)) (.spT (.lf 111800520 135541829) (.lf 131893701 160787108)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_51_p3 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 111936101 136036301) (.lf 132665009 161429213)) (.spT (.lf 112593260 136536269) (.lf 133443864 162078259))) (.spC (.spT (.lf 113311974 137028918) (.lf 134295673 162733949)) (.spT (.lf 113922671 137548369) (.lf 135019462 163391938)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_51 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 105304969 131380600) (.lf 123660881 155050066)) (.spT (.lf 105820160 131627797) (.lf 124265876 155413063))) (.spC (.spT (.lf 106442032 131852442) (.lf 124996148 155777486)) (.spT (.lf 107067549 132201545) (.lf 125730699 156267186)))) (.spC (.spC (.spT (.lf 107202816 132552024) (.lf 126469682 156759111)) (.spT (.lf 107832803 132905242) (.lf 127212893 157254585))) (.spC (.spT (.lf 108466504 133385141) (.lf 127960484 157877578)) (.spT (.lf 109103917 133742524) (.lf 128712455 158378892))))) (.spC (.spC (.spC (.spT (.lf 109853371 134196247) (.lf 129596604 159001847)) (.spT (.lf 110444558 134633384) (.lf 130294041 159572478))) (.spC (.spT (.lf 111147352 135175614) (.lf 131123144 160273403)) (.spT (.lf 111800520 135541829) (.lf 131893701 160787108)))) (.spC (.spC (.spT (.lf 111936101 136036301) (.lf 132665009 161429213)) (.spT (.lf 112593260 136536269) (.lf 133443864 162078259))) (.spC (.spT (.lf 113311974 137028918) (.lf 134295673 162733949)) (.spT (.lf 113922671 137548369) (.lf 135019462 163391938)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B3_sub_51_p0 c4_B3_sub_51_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B3_sub_51_p2 c4_B3_sub_51_p3))

private theorem c4_B3_sub_52_p0 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 196290091 249989619) (.lf 196290091 249989619)) (.lf 232640108 298153392)) (.spT (.spC (.lf 199479443 252414296) (.lf 199479443 252414296)) (.lf 236420080 301360641))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_52_p1 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 202727147 254652440) (.lf 202727147 254652440)) (.lf 240269211 304395675)) (.spT (.spC (.lf 205818412 256966733) (.lf 205818412 256966733)) (.lf 243932933 307468473))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_52_p2 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 208964235 259805178) (.lf 247661316 310595096)) (.spT (.lf 211945033 262248014) (.lf 251194113 313762432))) (.spC (.spT (.lf 214572089 264698281) (.lf 254897702 316972224)) (.spT (.lf 217525883 267491022) (.lf 258406618 319979867)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_52 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 196290091 249989619) (.lf 196290091 249989619)) (.lf 232640108 298153392)) (.spT (.spC (.lf 199479443 252414296) (.lf 199479443 252414296)) (.lf 236420080 301360641))) (.spC (.spT (.spC (.lf 202727147 254652440) (.lf 202727147 254652440)) (.lf 240269211 304395675)) (.spT (.spC (.lf 205818412 256966733) (.lf 205818412 256966733)) (.lf 243932933 307468473)))) (.spC (.spC (.spT (.lf 208964235 259805178) (.lf 247661316 310595096)) (.spT (.lf 211945033 262248014) (.lf 251194113 313762432))) (.spC (.spT (.lf 214572089 264698281) (.lf 254897702 316972224)) (.spT (.lf 217525883 267491022) (.lf 258406618 319979867))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B3_sub_52_p0 c4_B3_sub_52_p1) c4_B3_sub_52_p2)

private theorem c4_B3_sub_53_p0 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 376583418 497278358) (.lf 376583418 497278358)) (.lf 446321088 597526259)) (.spT (.spC (.lf 390836576 509058745) (.lf 390836576 509058745)) (.lf 463213719 612196175))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_53_p1 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 403689423 520423630) (.lf 403689423 520423630)) (.lf 478446723 626018317)) (.spT (.spC (.lf 415892126 530990091) (.lf 415892126 530990091)) (.lf 492909186 639295332))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_53 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 376583418 497278358) (.lf 376583418 497278358)) (.lf 446321088 597526259)) (.spT (.spC (.lf 390836576 509058745) (.lf 390836576 509058745)) (.lf 463213719 612196175))) (.spC (.spT (.spC (.lf 403689423 520423630) (.lf 403689423 520423630)) (.lf 478446723 626018317)) (.spT (.spC (.lf 415892126 530990091) (.lf 415892126 530990091)) (.lf 492909186 639295332)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B3_sub_53_p0 c4_B3_sub_53_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38659828 38659828) (.lf 39776155 48035931)) (.spT (.lf 38626926 38626926) (.lf 39776155 47997087))) (.spC (.spT (.lf 38595509 38595509) (.lf 39756733 47958234)) (.spT (.lf 38565530 38565530) (.lf 39756733 47919409)))) (.spC (.spC (.spT (.lf 38536946 38536946) (.lf 39756752 47900063)) (.spT (.lf 38509714 38509714) (.lf 39756752 47861238))) (.spC (.spT (.lf 38483793 38483793) (.lf 39756752 47841844)) (.spT (.lf 38459143 38459143) (.lf 39737349 47803038))))) (.spC (.spC (.spC (.spT (.lf 38435727 38435727) (.lf 39737340 47783654)) (.spT (.lf 38413508 38413508) (.lf 39737340 47744848))) (.spC (.spT (.lf 38392452 38392452) (.lf 39737330 47725445)) (.spT (.lf 38372525 38372525) (.lf 39737330 47706033)))) (.spC (.spC (.spT (.lf 38353695 38353695) (.lf 39756752 47686611)) (.spT (.lf 38335930 38335930) (.lf 39756752 47667198))) (.spC (.spT (.lf 38319201 38319201) (.lf 39756752 47647786)) (.spT (.lf 38303478 38303478) (.lf 39756752 47628373)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38288734 38288734) (.lf 39776089 47609169)) (.spT (.lf 38274941 38274941) (.lf 39776089 47589747))) (.spC (.spT (.lf 38262075 38262075) (.lf 39776089 47589747)) (.spT (.lf 38250109 38250109) (.lf 39795511 47570325)))) (.spC (.spC (.spT (.lf 38239021 38239021) (.lf 39795511 47550884)) (.spT (.lf 38228786 38228786) (.lf 39814942 47550884))) (.spC (.spT (.lf 38219382 38219382) (.lf 39814952 47531444)) (.spT (.lf 38210787 38210787) (.lf 39834393 47531444))))) (.spC (.spC (.spC (.spT (.lf 38202981 38202981) (.lf 39834307 47512031)) (.spT (.lf 38195944 38195944) (.lf 39853767 47512031))) (.spC (.spT (.lf 38189654 38189654) (.lf 39873227 47512041)) (.spT (.lf 38184095 38184095) (.lf 39873227 47492571)))) (.spC (.spC (.spT (.lf 38179247 38179247) (.lf 39892716 47492552)) (.spT (.lf 38175093 38175093) (.lf 39912194 47492552))) (.spC (.spT (.lf 38171615 38171615) (.lf 39931692 47492552)) (.spT (.lf 38168797 38168797) (.lf 39931692 47473054))))))) = true) ∧
    (evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 66962449 66962449) (.lf 68664426 85162101)) (.spT (.lf 66855663 66855663) (.lf 68664426 85027991))) (.spC (.spT (.lf 66765959 66765959) (.lf 68664410 84893897)) (.spT (.lf 66691796 66691796) (.lf 68697954 84826809)))) (.spC (.spC (.spT (.lf 66631809 66631809) (.lf 68765075 84759623)) (.spT (.lf 66584781 66584781) (.lf 68798651 84692470))) (.spC (.spT (.lf 66549624 66549624) (.lf 68865854 84658893)) (.spT (.lf 66525368 66525368) (.lf 68933106 84625267))))) (.spC (.spC (.spC (.spT (.lf 66511137 66511137) (.lf 68999293 84591148)) (.spT (.lf 66506147 66506147) (.lf 69100415 84591148))) (.spC (.spT (.lf 66509688 66509688) (.lf 69167929 84591148)) (.spT (.lf 66521117 66521117) (.lf 69269348 84591148)))) (.spC (.spC (.spT (.lf 66539853 66539853) (.lf 69370834 84624905)) (.spT (.lf 66565368 66565368) (.lf 69472502 84624905))) (.spC (.spT (.lf 66597180 66597180) (.lf 69574401 84658811)) (.spT (.lf 66634851 66634851) (.lf 69676416 84692816)))))) (.spC (.spC (.spC (.spC (.spT (.lf 66677980 66677980) (.lf 69809017 84755673)) (.spT (.lf 66726199 66726199) (.lf 69945496 84823912))) (.spC (.spT (.lf 66779173 66779173) (.lf 70048089 84858115)) (.spT (.lf 66836592 66836592) (.lf 70185035 84926589)))) (.spC (.spC (.spT (.lf 66898173 66898173) (.lf 70322016 84994962)) (.spT (.lf 66963653 66963653) (.lf 70459498 85063703))) (.spC (.spT (.lf 67032791 67032791) (.lf 70597216 85132528)) (.spT (.lf 67105364 67105364) (.lf 70700680 85235992))))) (.spC (.spC (.spC (.spT (.lf 67181166 67181166) (.lf 70872703 85304694)) (.spT (.lf 67260007 67260007) (.lf 71011262 85408613))) (.spC (.spT (.lf 67341708 67341708) (.lf 71149820 85477892)) (.spT (.lf 67426107 67426107) (.lf 71288989 85582268)))) (.spC (.spC (.spT (.lf 67513049 67513049) (.lf 71463702 85687124)) (.spT (.lf 67602394 67602394) (.lf 71603416 85791909))) (.spC (.spT (.lf 67694008 67694008) (.lf 71743403 85861903)) (.spT (.lf 67787769 67787769) (.lf 71883664 85967098))))))) = true) ∧
    (evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 105304969 131380600) (.lf 123660881 155050066)) (.spT (.lf 105820160 131627797) (.lf 124265876 155413063))) (.spC (.spT (.lf 106442032 131852442) (.lf 124996148 155777486)) (.spT (.lf 107067549 132201545) (.lf 125730699 156267186)))) (.spC (.spC (.spT (.lf 107202816 132552024) (.lf 126469682 156759111)) (.spT (.lf 107832803 132905242) (.lf 127212893 157254585))) (.spC (.spT (.lf 108466504 133385141) (.lf 127960484 157877578)) (.spT (.lf 109103917 133742524) (.lf 128712455 158378892))))) (.spC (.spC (.spC (.spT (.lf 109853371 134196247) (.lf 129596604 159001847)) (.spT (.lf 110444558 134633384) (.lf 130294041 159572478))) (.spC (.spT (.lf 111147352 135175614) (.lf 131123144 160273403)) (.spT (.lf 111800520 135541829) (.lf 131893701 160787108)))) (.spC (.spC (.spT (.lf 111936101 136036301) (.lf 132665009 161429213)) (.spT (.lf 112593260 136536269) (.lf 133443864 162078259))) (.spC (.spT (.lf 113311974 137028918) (.lf 134295673 162733949)) (.spT (.lf 113922671 137548369) (.lf 135019462 163391938)))))) = true) ∧
    (evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 196290091 249989619) (.lf 196290091 249989619)) (.lf 232640108 298153392)) (.spT (.spC (.lf 199479443 252414296) (.lf 199479443 252414296)) (.lf 236420080 301360641))) (.spC (.spT (.spC (.lf 202727147 254652440) (.lf 202727147 254652440)) (.lf 240269211 304395675)) (.spT (.spC (.lf 205818412 256966733) (.lf 205818412 256966733)) (.lf 243932933 307468473)))) (.spC (.spC (.spT (.lf 208964235 259805178) (.lf 247661316 310595096)) (.spT (.lf 211945033 262248014) (.lf 251194113 313762432))) (.spC (.spT (.lf 214572089 264698281) (.lf 254897702 316972224)) (.spT (.lf 217525883 267491022) (.lf 258406618 319979867))))) = true) ∧
    (evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 376583418 497278358) (.lf 376583418 497278358)) (.lf 446321088 597526259)) (.spT (.spC (.lf 390836576 509058745) (.lf 390836576 509058745)) (.lf 463213719 612196175))) (.spC (.spT (.spC (.lf 403689423 520423630) (.lf 403689423 520423630)) (.lf 478446723 626018317)) (.spT (.spC (.lf 415892126 530990091) (.lf 415892126 530990091)) (.lf 492909186 639295332)))) = true) :=
  ⟨c4_B3_sub_49, c4_B3_sub_50, c4_B3_sub_51, c4_B3_sub_52, c4_B3_sub_53⟩
