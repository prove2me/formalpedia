-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P03_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:34:28.952365+00:00
-- url     : https://prove2.me/submissions/01738069-fcac-48f6-b749-6e2b323ef641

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_61_p0 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65109368 65109368) (.lf 70097691 80119481)) (.spT (.lf 65005537 65005537) (.lf 70097691 80016849))) (.spC (.spT (.lf 64918315 64918315) (.lf 70097691 79948444)) (.spT (.lf 64846205 64846205) (.lf 70097691 79879989)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_61_p1 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64787878 64787878) (.lf 70131918 79845712)) (.spT (.lf 64742151 64742151) (.lf 70166179 79811451))) (.spC (.spT (.lf 64707968 64707968) (.lf 70200440 79777173)) (.spT (.lf 64684382 64684382) (.lf 70269028 79777173)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_61_p2 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64670546 64670546) (.lf 70302821 79776771)) (.spT (.lf 64665694 64665694) (.lf 70371510 79776771))) (.spC (.spT (.lf 64669136 64669136) (.lf 70440266 79811149)) (.spT (.lf 60623320 68547578) (.lf 70543500 79845561)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_61_p3 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60682408 68571012) (.lf 70612256 79880006)) (.spT (.lf 60771385 68588942) (.lf 70715793 79914518))) (.spC (.spT (.lf 60830761 68612423) (.lf 70784885 79949064)) (.spT (.lf 60643003 68388059) (.lf 70888625 80018224)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_61_p4 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60757610 68429915) (.lf 71022594 80082059)) (.spT (.lf 60846653 68482230) (.lf 71126682 80151451))) (.spC (.spT (.lf 60935959 68534665) (.lf 71231075 80221013)) (.spT (.lf 61025264 68587133) (.lf 71335468 80290608)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_61_p5 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61114686 68639733) (.lf 71439999 80360358)) (.spT (.lf 60954560 68721569) (.lf 71579666 80465108))) (.spC (.spT (.lf 61073612 68768501) (.lf 71719471 80534976)) (.spT (.lf 61163162 68856408) (.lf 71824631 80640137)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_61_p6 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61282912 68938577) (.lf 71965254 80745377)) (.spT (.lf 61402722 69021016) (.lf 72105949 80850898))) (.spC (.spT (.lf 61492785 69074183) (.lf 72211711 80921417)) (.spT (.lf 61613005 68874276) (.lf 72352887 81027300)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_61_p7 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61733301 68956517) (.lf 72494151 81133269)) (.spT (.lf 61853992 69039008) (.lf 72635880 81239566))) (.spC (.spT (.lf 61974918 69121590) (.lf 72777886 81346001)) (.spT (.lf 62096081 69239975) (.lf 72920169 81488284)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_61 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 65109368 65109368) (.lf 70097691 80119481)) (.spT (.lf 65005537 65005537) (.lf 70097691 80016849))) (.spC (.spT (.lf 64918315 64918315) (.lf 70097691 79948444)) (.spT (.lf 64846205 64846205) (.lf 70097691 79879989)))) (.spC (.spC (.spT (.lf 64787878 64787878) (.lf 70131918 79845712)) (.spT (.lf 64742151 64742151) (.lf 70166179 79811451))) (.spC (.spT (.lf 64707968 64707968) (.lf 70200440 79777173)) (.spT (.lf 64684382 64684382) (.lf 70269028 79777173))))) (.spC (.spC (.spC (.spT (.lf 64670546 64670546) (.lf 70302821 79776771)) (.spT (.lf 64665694 64665694) (.lf 70371510 79776771))) (.spC (.spT (.lf 64669136 64669136) (.lf 70440266 79811149)) (.spT (.lf 60623320 68547578) (.lf 70543500 79845561)))) (.spC (.spC (.spT (.lf 60682408 68571012) (.lf 70612256 79880006)) (.spT (.lf 60771385 68588942) (.lf 70715793 79914518))) (.spC (.spT (.lf 60830761 68612423) (.lf 70784885 79949064)) (.spT (.lf 60643003 68388059) (.lf 70888625 80018224)))))) (.spC (.spC (.spC (.spC (.spT (.lf 60757610 68429915) (.lf 71022594 80082059)) (.spT (.lf 60846653 68482230) (.lf 71126682 80151451))) (.spC (.spT (.lf 60935959 68534665) (.lf 71231075 80221013)) (.spT (.lf 61025264 68587133) (.lf 71335468 80290608)))) (.spC (.spC (.spT (.lf 61114686 68639733) (.lf 71439999 80360358)) (.spT (.lf 60954560 68721569) (.lf 71579666 80465108))) (.spC (.spT (.lf 61073612 68768501) (.lf 71719471 80534976)) (.spT (.lf 61163162 68856408) (.lf 71824631 80640137))))) (.spC (.spC (.spC (.spT (.lf 61282912 68938577) (.lf 71965254 80745377)) (.spT (.lf 61402722 69021016) (.lf 72105949 80850898))) (.spC (.spT (.lf 61492785 69074183) (.lf 72211711 80921417)) (.spT (.lf 61613005 68874276) (.lf 72352887 81027300)))) (.spC (.spC (.spT (.lf 61733301 68956517) (.lf 72494151 81133269)) (.spT (.lf 61853992 69039008) (.lf 72635880 81239566))) (.spC (.spT (.lf 61974918 69121590) (.lf 72777886 81346001)) (.spT (.lf 62096081 69239975) (.lf 72920169 81488284))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) c4_B2a_sub_61_p0 c4_B2a_sub_61_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) c4_B2a_sub_61_p2 c4_B2a_sub_61_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) c4_B2a_sub_61_p4 c4_B2a_sub_61_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B2a_sub_61_p6 c4_B2a_sub_61_p7)))

private theorem c4_B2a_sub_62_p0 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 107529219 124231271) (.lf 107529219 124231271)) (.lf 126272844 145934416)) (.spT (.spC (.lf 108055291 124557532) (.lf 108055291 124557532)) (.lf 126890617 146366857))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_62_p1 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 108583635 123951115) (.lf 108583635 123951115)) (.lf 127511058 146863258)) (.spT (.spC (.lf 109115387 124776549) (.lf 109115387 124776549)) (.lf 128135500 147300368))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_62_p2 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 109246990 125201891) (.lf 109246990 125201891)) (.lf 128881242 147856797)) (.spT (.spC (.lf 110341645 125204850) (.lf 110341645 125204850)) (.lf 129575509 148487949))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_62_p3 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 109917635 125587462) (.lf 109917635 125587462)) (.lf 130272753 148995847)) (.spT (.spC (.lf 110564209 126088357) (.lf 110564209 126088357)) (.lf 162314726 162314726))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_62_p4 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 111623060 126618040) (.lf 111623060 126618040)) (.lf 163182709 163182709)) (.spT (.spC (.lf 112279023 127123867) (.lf 112279023 127123867)) (.lf 164056828 164056828))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_62_p5 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 112938852 127631916) (.lf 112938852 127631916)) (.lf 164935574 164935574)) (.spT (.spC (.lf 113079034 128143705) (.lf 113079034 128143705)) (.lf 165817720 165817720))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_62_p6 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 113746889 128660956) (.lf 113746889 128660956)) (.lf 166702265 166702265)) (.spT (.spC (.lf 114303380 129201990) (.lf 114303380 129201990)) (.lf 167588395 167588395))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_62_p7 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 114973792 129722128) (.lf 114973792 129722128)) (.lf 168475444 168475444)) (.spT (.spC (.lf 115536837 130269533) (.lf 115536837 130269533)) (.lf 169362869 169362869))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_62 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 107529219 124231271) (.lf 107529219 124231271)) (.lf 126272844 145934416)) (.spT (.spC (.lf 108055291 124557532) (.lf 108055291 124557532)) (.lf 126890617 146366857))) (.spC (.spT (.spC (.lf 108583635 123951115) (.lf 108583635 123951115)) (.lf 127511058 146863258)) (.spT (.spC (.lf 109115387 124776549) (.lf 109115387 124776549)) (.lf 128135500 147300368)))) (.spC (.spC (.spT (.spC (.lf 109246990 125201891) (.lf 109246990 125201891)) (.lf 128881242 147856797)) (.spT (.spC (.lf 110341645 125204850) (.lf 110341645 125204850)) (.lf 129575509 148487949))) (.spC (.spT (.spC (.lf 109917635 125587462) (.lf 109917635 125587462)) (.lf 130272753 148995847)) (.spT (.spC (.lf 110564209 126088357) (.lf 110564209 126088357)) (.lf 162314726 162314726))))) (.spC (.spC (.spC (.spT (.spC (.lf 111623060 126618040) (.lf 111623060 126618040)) (.lf 163182709 163182709)) (.spT (.spC (.lf 112279023 127123867) (.lf 112279023 127123867)) (.lf 164056828 164056828))) (.spC (.spT (.spC (.lf 112938852 127631916) (.lf 112938852 127631916)) (.lf 164935574 164935574)) (.spT (.spC (.lf 113079034 128143705) (.lf 113079034 128143705)) (.lf 165817720 165817720)))) (.spC (.spC (.spT (.spC (.lf 113746889 128660956) (.lf 113746889 128660956)) (.lf 166702265 166702265)) (.spT (.spC (.lf 114303380 129201990) (.lf 114303380 129201990)) (.lf 167588395 167588395))) (.spC (.spT (.spC (.lf 114973792 129722128) (.lf 114973792 129722128)) (.lf 168475444 168475444)) (.spT (.spC (.lf 115536837 130269533) (.lf 115536837 130269533)) (.lf 169362869 169362869)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) c4_B2a_sub_62_p0 c4_B2a_sub_62_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) c4_B2a_sub_62_p2 c4_B2a_sub_62_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) c4_B2a_sub_62_p4 c4_B2a_sub_62_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B2a_sub_62_p6 c4_B2a_sub_62_p7)))

private theorem c4_B2a_sub_63_p0 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 200447273 235343710) (.lf 200447273 235343710)) (.lf 273759007 326287380)) (.spT (.spC (.lf 203006449 237347469) (.lf 203403722 237943378)) (.lf 277796750 330228400))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_63_p1 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 205797865 239940229) (.lf 206402560 240343359)) (.lf 282847953 333988965)) (.spT (.spC (.spT (.lf 204452373 204452373) (.lf 208631679 242409275)) (.lf 209449842 243022898)) (.lf 287023858 338051067))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_63_p2 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 206883639 206883639) (.lf 211716445 245087148)) (.lf 212546706 245502278)) (.lf 317174605 317174605)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_63_p3 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 209316609 209316609) (.lf 214210084 247637737)) (.spT (.lf 210531088 210531088) (.lf 215788253 248900272))) (.lf 321293619 321293619)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_63_p4 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 211743270 211743270) (.lf 217224613 250128460)) (.spT (.lf 212952640 212952640) (.lf 218604153 251401882))) (.lf 325356225 325356225)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_63_p5 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 214158804 214158804) (.lf 219999182 252644714)) (.spT (.lf 215361472 215361472) (.lf 221504552 253935032))) (.lf 329364218 329364218)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_63 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 200447273 235343710) (.lf 200447273 235343710)) (.lf 273759007 326287380)) (.spT (.spC (.lf 203006449 237347469) (.lf 203403722 237943378)) (.lf 277796750 330228400))) (.spC (.spT (.spC (.lf 205797865 239940229) (.lf 206402560 240343359)) (.lf 282847953 333988965)) (.spT (.spC (.spT (.lf 204452373 204452373) (.lf 208631679 242409275)) (.lf 209449842 243022898)) (.lf 287023858 338051067)))) (.spC (.spC (.spT (.spC (.spT (.lf 206883639 206883639) (.lf 211716445 245087148)) (.lf 212546706 245502278)) (.lf 317174605 317174605)) (.spT (.spC (.spT (.lf 209316609 209316609) (.lf 214210084 247637737)) (.spT (.lf 210531088 210531088) (.lf 215788253 248900272))) (.lf 321293619 321293619))) (.spC (.spT (.spC (.spT (.lf 211743270 211743270) (.lf 217224613 250128460)) (.spT (.lf 212952640 212952640) (.lf 218604153 251401882))) (.lf 325356225 325356225)) (.spT (.spC (.spT (.lf 214158804 214158804) (.lf 219999182 252644714)) (.spT (.lf 215361472 215361472) (.lf 221504552 253935032))) (.lf 329364218 329364218))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B2a_sub_63_p0 c4_B2a_sub_63_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) c4_B2a_sub_63_p2 c4_B2a_sub_63_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B2a_sub_63_p4 c4_B2a_sub_63_p5)))

private theorem c4_B2a_sub_64_p0 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 345616766 418598401) (.lf 381370225 465524815)) (.spT (.lf 351739898 424144556) (.lf 388126784 472281374))) (.spC (.lf 524954057 659685524) (.lf 524954057 659685524))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_64_p1 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 357465202 429489215) (.lf 394444361 477639161)) (.spT (.lf 363273352 434727436) (.lf 400853353 483659730))) (.spC (.lf 543217866 677972328) (.lf 543217866 677972328))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_64_p2 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 368636684 439866205) (.lf 407210318 489574496)) (.spT (.lf 374482692 445147026) (.lf 413222281 495185662))) (.lf 562422883 695688351)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_64_p3 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 379632608 450246688) (.lf 418904947 500973459)) (.spT (.lf 384412678 454862316) (.lf 425095661 506338744))) (.lf 577188499 710280718)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_64 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 345616766 418598401) (.lf 381370225 465524815)) (.spT (.lf 351739898 424144556) (.lf 388126784 472281374))) (.spC (.lf 524954057 659685524) (.lf 524954057 659685524))) (.spT (.spC (.spT (.lf 357465202 429489215) (.lf 394444361 477639161)) (.spT (.lf 363273352 434727436) (.lf 400853353 483659730))) (.spC (.lf 543217866 677972328) (.lf 543217866 677972328)))) (.spC (.spT (.spC (.spT (.lf 368636684 439866205) (.lf 407210318 489574496)) (.spT (.lf 374482692 445147026) (.lf 413222281 495185662))) (.lf 562422883 695688351)) (.spT (.spC (.spT (.lf 379632608 450246688) (.lf 418904947 500973459)) (.spT (.lf 384412678 454862316) (.lf 425095661 506338744))) (.lf 577188499 710280718)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B2a_sub_64_p0 c4_B2a_sub_64_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B2a_sub_64_p2 c4_B2a_sub_64_p3))

private theorem c4_B2a_sub_65_p0 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 661872234 858035297) (.lf 728771148 960518740)) (.spT (.lf 685802652 882229935) (.lf 753499910 985247501))) (.spC (.lf 1004417435 1401165786) (.lf 1004417435 1401165786))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_65_p1 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 706956175 903002397) (.lf 780089573 1009655269)) (.spT (.lf 731176464 923085003) (.lf 803352681 1032918377))) (.spC (.lf 1070871315 1464886558) (.lf 1070871315 1464886558))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_65 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 661872234 858035297) (.lf 728771148 960518740)) (.spT (.lf 685802652 882229935) (.lf 753499910 985247501))) (.spC (.lf 1004417435 1401165786) (.lf 1004417435 1401165786))) (.spT (.spC (.spT (.lf 706956175 903002397) (.lf 780089573 1009655269)) (.spT (.lf 731176464 923085003) (.lf 803352681 1032918377))) (.spC (.lf 1070871315 1464886558) (.lf 1070871315 1464886558)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B2a_sub_65_p0 c4_B2a_sub_65_p1)

theorem c4_B2a_sub_66 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1247526411 1848621846) (.lf 1247526411 1848621846)) (.lf 1364815219 2083199462)) (.spT (.lf 1326754399 1928301276) (.lf 1451491992 2166436681))) (.spC (.spT (.lf 1696961368 2836255716) (.lf 1806328940 3111438641)) (.lf 1857109272 3147710306))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_bot_s1_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 65109368 65109368) (.lf 70097691 80119481)) (.spT (.lf 65005537 65005537) (.lf 70097691 80016849))) (.spC (.spT (.lf 64918315 64918315) (.lf 70097691 79948444)) (.spT (.lf 64846205 64846205) (.lf 70097691 79879989)))) (.spC (.spC (.spT (.lf 64787878 64787878) (.lf 70131918 79845712)) (.spT (.lf 64742151 64742151) (.lf 70166179 79811451))) (.spC (.spT (.lf 64707968 64707968) (.lf 70200440 79777173)) (.spT (.lf 64684382 64684382) (.lf 70269028 79777173))))) (.spC (.spC (.spC (.spT (.lf 64670546 64670546) (.lf 70302821 79776771)) (.spT (.lf 64665694 64665694) (.lf 70371510 79776771))) (.spC (.spT (.lf 64669136 64669136) (.lf 70440266 79811149)) (.spT (.lf 60623320 68547578) (.lf 70543500 79845561)))) (.spC (.spC (.spT (.lf 60682408 68571012) (.lf 70612256 79880006)) (.spT (.lf 60771385 68588942) (.lf 70715793 79914518))) (.spC (.spT (.lf 60830761 68612423) (.lf 70784885 79949064)) (.spT (.lf 60643003 68388059) (.lf 70888625 80018224)))))) (.spC (.spC (.spC (.spC (.spT (.lf 60757610 68429915) (.lf 71022594 80082059)) (.spT (.lf 60846653 68482230) (.lf 71126682 80151451))) (.spC (.spT (.lf 60935959 68534665) (.lf 71231075 80221013)) (.spT (.lf 61025264 68587133) (.lf 71335468 80290608)))) (.spC (.spC (.spT (.lf 61114686 68639733) (.lf 71439999 80360358)) (.spT (.lf 60954560 68721569) (.lf 71579666 80465108))) (.spC (.spT (.lf 61073612 68768501) (.lf 71719471 80534976)) (.spT (.lf 61163162 68856408) (.lf 71824631 80640137))))) (.spC (.spC (.spC (.spT (.lf 61282912 68938577) (.lf 71965254 80745377)) (.spT (.lf 61402722 69021016) (.lf 72105949 80850898))) (.spC (.spT (.lf 61492785 69074183) (.lf 72211711 80921417)) (.spT (.lf 61613005 68874276) (.lf 72352887 81027300)))) (.spC (.spC (.spT (.lf 61733301 68956517) (.lf 72494151 81133269)) (.spT (.lf 61853992 69039008) (.lf 72635880 81239566))) (.spC (.spT (.lf 61974918 69121590) (.lf 72777886 81346001)) (.spT (.lf 62096081 69239975) (.lf 72920169 81488284))))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 107529219 124231271) (.lf 107529219 124231271)) (.lf 126272844 145934416)) (.spT (.spC (.lf 108055291 124557532) (.lf 108055291 124557532)) (.lf 126890617 146366857))) (.spC (.spT (.spC (.lf 108583635 123951115) (.lf 108583635 123951115)) (.lf 127511058 146863258)) (.spT (.spC (.lf 109115387 124776549) (.lf 109115387 124776549)) (.lf 128135500 147300368)))) (.spC (.spC (.spT (.spC (.lf 109246990 125201891) (.lf 109246990 125201891)) (.lf 128881242 147856797)) (.spT (.spC (.lf 110341645 125204850) (.lf 110341645 125204850)) (.lf 129575509 148487949))) (.spC (.spT (.spC (.lf 109917635 125587462) (.lf 109917635 125587462)) (.lf 130272753 148995847)) (.spT (.spC (.lf 110564209 126088357) (.lf 110564209 126088357)) (.lf 162314726 162314726))))) (.spC (.spC (.spC (.spT (.spC (.lf 111623060 126618040) (.lf 111623060 126618040)) (.lf 163182709 163182709)) (.spT (.spC (.lf 112279023 127123867) (.lf 112279023 127123867)) (.lf 164056828 164056828))) (.spC (.spT (.spC (.lf 112938852 127631916) (.lf 112938852 127631916)) (.lf 164935574 164935574)) (.spT (.spC (.lf 113079034 128143705) (.lf 113079034 128143705)) (.lf 165817720 165817720)))) (.spC (.spC (.spT (.spC (.lf 113746889 128660956) (.lf 113746889 128660956)) (.lf 166702265 166702265)) (.spT (.spC (.lf 114303380 129201990) (.lf 114303380 129201990)) (.lf 167588395 167588395))) (.spC (.spT (.spC (.lf 114973792 129722128) (.lf 114973792 129722128)) (.lf 168475444 168475444)) (.spT (.spC (.lf 115536837 130269533) (.lf 115536837 130269533)) (.lf 169362869 169362869)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 200447273 235343710) (.lf 200447273 235343710)) (.lf 273759007 326287380)) (.spT (.spC (.lf 203006449 237347469) (.lf 203403722 237943378)) (.lf 277796750 330228400))) (.spC (.spT (.spC (.lf 205797865 239940229) (.lf 206402560 240343359)) (.lf 282847953 333988965)) (.spT (.spC (.spT (.lf 204452373 204452373) (.lf 208631679 242409275)) (.lf 209449842 243022898)) (.lf 287023858 338051067)))) (.spC (.spC (.spT (.spC (.spT (.lf 206883639 206883639) (.lf 211716445 245087148)) (.lf 212546706 245502278)) (.lf 317174605 317174605)) (.spT (.spC (.spT (.lf 209316609 209316609) (.lf 214210084 247637737)) (.spT (.lf 210531088 210531088) (.lf 215788253 248900272))) (.lf 321293619 321293619))) (.spC (.spT (.spC (.spT (.lf 211743270 211743270) (.lf 217224613 250128460)) (.spT (.lf 212952640 212952640) (.lf 218604153 251401882))) (.lf 325356225 325356225)) (.spT (.spC (.spT (.lf 214158804 214158804) (.lf 219999182 252644714)) (.spT (.lf 215361472 215361472) (.lf 221504552 253935032))) (.lf 329364218 329364218))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 345616766 418598401) (.lf 381370225 465524815)) (.spT (.lf 351739898 424144556) (.lf 388126784 472281374))) (.spC (.lf 524954057 659685524) (.lf 524954057 659685524))) (.spT (.spC (.spT (.lf 357465202 429489215) (.lf 394444361 477639161)) (.spT (.lf 363273352 434727436) (.lf 400853353 483659730))) (.spC (.lf 543217866 677972328) (.lf 543217866 677972328)))) (.spC (.spT (.spC (.spT (.lf 368636684 439866205) (.lf 407210318 489574496)) (.spT (.lf 374482692 445147026) (.lf 413222281 495185662))) (.lf 562422883 695688351)) (.spT (.spC (.spT (.lf 379632608 450246688) (.lf 418904947 500973459)) (.spT (.lf 384412678 454862316) (.lf 425095661 506338744))) (.lf 577188499 710280718)))) = true) ∧
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 661872234 858035297) (.lf 728771148 960518740)) (.spT (.lf 685802652 882229935) (.lf 753499910 985247501))) (.spC (.lf 1004417435 1401165786) (.lf 1004417435 1401165786))) (.spT (.spC (.spT (.lf 706956175 903002397) (.lf 780089573 1009655269)) (.spT (.lf 731176464 923085003) (.lf 803352681 1032918377))) (.spC (.lf 1070871315 1464886558) (.lf 1070871315 1464886558)))) = true) ∧
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1247526411 1848621846) (.lf 1247526411 1848621846)) (.lf 1364815219 2083199462)) (.spT (.lf 1326754399 1928301276) (.lf 1451491992 2166436681))) (.spC (.spT (.lf 1696961368 2836255716) (.lf 1806328940 3111438641)) (.lf 1857109272 3147710306))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B2a_sub_61, c4_B2a_sub_62, c4_B2a_sub_63, c4_B2a_sub_64, c4_B2a_sub_65, c4_B2a_sub_66, c4_B2a_bot_s1_0⟩
