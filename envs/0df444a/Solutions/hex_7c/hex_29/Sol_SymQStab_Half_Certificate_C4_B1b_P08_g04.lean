-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P08_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:43:14.481763+00:00
-- url     : https://prove2.me/submissions/ae557631-ea7c-4a9d-9efb-1366179c0c20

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_168_p0 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41815306 41815306) (.lf 46569154 47591778)) (.spT (.lf 41747950 41747950) (.lf 46523721 47523628))) (.spC (.spT (.lf 41681909 41681909) (.lf 46455571 47432805)) (.spT (.lf 41617171 41617171) (.lf 46387587 47342160)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_168_p1 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41553722 41553722) (.lf 46319647 47274231)) (.spT (.lf 41491549 41491549) (.lf 46251829 47183807))) (.spC (.spT (.lf 41430642 41430642) (.lf 46206749 47116187)) (.spT (.lf 41370987 41370987) (.lf 46161669 47048568)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_168_p2 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41312573 41312573) (.lf 46071166 46957942)) (.spT (.lf 41255389 41255389) (.lf 46026197 46890488))) (.spC (.spT (.lf 41199423 41199423) (.lf 45981172 46822990)) (.spT (.lf 41144666 41144666) (.lf 45913883 46755701)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_168_p3 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41091107 41091107) (.lf 45869242 46688629)) (.spT (.lf 41038735 41038735) (.lf 45824469 46621471))) (.spC (.spT (.lf 40987540 40987540) (.lf 45779741 46554356)) (.spT (.lf 40937514 40937514) (.lf 45712713 46487329)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_168_p4 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40888647 40888647) (.lf 45670956 46423427)) (.spT (.lf 40840929 40840929) (.lf 45626377 46356559))) (.spC (.spT (.lf 40794352 40794352) (.lf 45581842 46289734)) (.spT (.lf 40748907 40748907) (.lf 45537350 46222997)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_168_p5 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40704585 40704585) (.lf 45492901 46178548)) (.spT (.lf 40661380 40661380) (.lf 45448496 46111941))) (.spC (.spT (.lf 40619283 40619283) (.lf 45426326 46067611)) (.spT (.lf 40578285 40578285) (.lf 45381986 46001101)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_168_p6 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40538381 40538381) (.lf 45337505 45956760)) (.spT (.lf 40499562 40499562) (.lf 45315367 45912485))) (.spC (.spT (.lf 40461821 40461821) (.lf 45271125 45846116)) (.spT (.lf 40425153 40425153) (.lf 45249020 45801906)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_168_p7 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40389550 40389550) (.lf 45205047 45757986)) (.spT (.lf 40355006 40355006) (.lf 45182974 45713841))) (.spC (.spT (.lf 40321515 40321515) (.lf 45160933 45669749)) (.spT (.lf 40289070 40289070) (.lf 45116852 45625668)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_168 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41815306 41815306) (.lf 46569154 47591778)) (.spT (.lf 41747950 41747950) (.lf 46523721 47523628))) (.spC (.spT (.lf 41681909 41681909) (.lf 46455571 47432805)) (.spT (.lf 41617171 41617171) (.lf 46387587 47342160)))) (.spC (.spC (.spT (.lf 41553722 41553722) (.lf 46319647 47274231)) (.spT (.lf 41491549 41491549) (.lf 46251829 47183807))) (.spC (.spT (.lf 41430642 41430642) (.lf 46206749 47116187)) (.spT (.lf 41370987 41370987) (.lf 46161669 47048568))))) (.spC (.spC (.spC (.spT (.lf 41312573 41312573) (.lf 46071166 46957942)) (.spT (.lf 41255389 41255389) (.lf 46026197 46890488))) (.spC (.spT (.lf 41199423 41199423) (.lf 45981172 46822990)) (.spT (.lf 41144666 41144666) (.lf 45913883 46755701)))) (.spC (.spC (.spT (.lf 41091107 41091107) (.lf 45869242 46688629)) (.spT (.lf 41038735 41038735) (.lf 45824469 46621471))) (.spC (.spT (.lf 40987540 40987540) (.lf 45779741 46554356)) (.spT (.lf 40937514 40937514) (.lf 45712713 46487329)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40888647 40888647) (.lf 45670956 46423427)) (.spT (.lf 40840929 40840929) (.lf 45626377 46356559))) (.spC (.spT (.lf 40794352 40794352) (.lf 45581842 46289734)) (.spT (.lf 40748907 40748907) (.lf 45537350 46222997)))) (.spC (.spC (.spT (.lf 40704585 40704585) (.lf 45492901 46178548)) (.spT (.lf 40661380 40661380) (.lf 45448496 46111941))) (.spC (.spT (.lf 40619283 40619283) (.lf 45426326 46067611)) (.spT (.lf 40578285 40578285) (.lf 45381986 46001101))))) (.spC (.spC (.spC (.spT (.lf 40538381 40538381) (.lf 45337505 45956760)) (.spT (.lf 40499562 40499562) (.lf 45315367 45912485))) (.spC (.spT (.lf 40461821 40461821) (.lf 45271125 45846116)) (.spT (.lf 40425153 40425153) (.lf 45249020 45801906)))) (.spC (.spC (.spT (.lf 40389550 40389550) (.lf 45205047 45757986)) (.spT (.lf 40355006 40355006) (.lf 45182974 45713841))) (.spC (.spT (.lf 40321515 40321515) (.lf 45160933 45669749)) (.spT (.lf 40289070 40289070) (.lf 45116852 45625668))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B1b_sub_168_p0 c4_B1b_sub_168_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B1b_sub_168_p2 c4_B1b_sub_168_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B1b_sub_168_p4 c4_B1b_sub_168_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B1b_sub_168_p6 c4_B1b_sub_168_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41815306 41815306) (.lf 46569154 47591778)) (.spT (.lf 41747950 41747950) (.lf 46523721 47523628))) (.spC (.spT (.lf 41681909 41681909) (.lf 46455571 47432805)) (.spT (.lf 41617171 41617171) (.lf 46387587 47342160)))) (.spC (.spC (.spT (.lf 41553722 41553722) (.lf 46319647 47274231)) (.spT (.lf 41491549 41491549) (.lf 46251829 47183807))) (.spC (.spT (.lf 41430642 41430642) (.lf 46206749 47116187)) (.spT (.lf 41370987 41370987) (.lf 46161669 47048568))))) (.spC (.spC (.spC (.spT (.lf 41312573 41312573) (.lf 46071166 46957942)) (.spT (.lf 41255389 41255389) (.lf 46026197 46890488))) (.spC (.spT (.lf 41199423 41199423) (.lf 45981172 46822990)) (.spT (.lf 41144666 41144666) (.lf 45913883 46755701)))) (.spC (.spC (.spT (.lf 41091107 41091107) (.lf 45869242 46688629)) (.spT (.lf 41038735 41038735) (.lf 45824469 46621471))) (.spC (.spT (.lf 40987540 40987540) (.lf 45779741 46554356)) (.spT (.lf 40937514 40937514) (.lf 45712713 46487329)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40888647 40888647) (.lf 45670956 46423427)) (.spT (.lf 40840929 40840929) (.lf 45626377 46356559))) (.spC (.spT (.lf 40794352 40794352) (.lf 45581842 46289734)) (.spT (.lf 40748907 40748907) (.lf 45537350 46222997)))) (.spC (.spC (.spT (.lf 40704585 40704585) (.lf 45492901 46178548)) (.spT (.lf 40661380 40661380) (.lf 45448496 46111941))) (.spC (.spT (.lf 40619283 40619283) (.lf 45426326 46067611)) (.spT (.lf 40578285 40578285) (.lf 45381986 46001101))))) (.spC (.spC (.spC (.spT (.lf 40538381 40538381) (.lf 45337505 45956760)) (.spT (.lf 40499562 40499562) (.lf 45315367 45912485))) (.spC (.spT (.lf 40461821 40461821) (.lf 45271125 45846116)) (.spT (.lf 40425153 40425153) (.lf 45249020 45801906)))) (.spC (.spC (.spT (.lf 40389550 40389550) (.lf 45205047 45757986)) (.spT (.lf 40355006 40355006) (.lf 45182974 45713841))) (.spC (.spT (.lf 40321515 40321515) (.lf 45160933 45669749)) (.spT (.lf 40289070 40289070) (.lf 45116852 45625668))))))) = true) :=
  c4_B1b_sub_168
