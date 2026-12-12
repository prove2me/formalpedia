-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P13_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:14:44.855575+00:00
-- url     : https://prove2.me/submissions/8683c7b4-0d9f-410a-a308-146ed859195d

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_191_p0 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 205715109 205715109) (.lf 248360365 248360365)) (.spT (.lf 207192846 207192846) (.lf 250214384 250214384))) (.spC (.spT (.lf 291005620 291005620) (.lf 307587149 316025014)) (.spT (.lf 293235922 293235922) (.lf 310301154 318437462)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_191_p1 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 208743609 208743609) (.lf 252154496 252154496)) (.spT (.lf 210365059 210365059) (.lf 254178081 254178081))) (.spC (.spT (.lf 295565384 295565384) (.lf 312738855 320641940)) (.spT (.lf 297991104 297991104) (.lf 315498316 323094794)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_191_p2 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 212055283 212055283) (.lf 256283012 256283012)) (.spT (.lf 213812742 213812742) (.lf 258467599 258467599))) (.spC (.spT (.lf 300510742 300510742) (.lf 318277865 325878551)) (.spT (.lf 303122455 303122455) (.lf 321086199 328530867)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_191_p3 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 215636235 215636235) (.lf 260730541 260730541)) (.spT (.lf 217524862 217524862) (.lf 263070890 263070890))) (.spC (.spT (.lf 305824846 305824846) (.lf 323917897 331398193)) (.spT (.lf 308616918 308616918) (.lf 327414558 334259097)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_191 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 205715109 205715109) (.lf 248360365 248360365)) (.spT (.lf 207192846 207192846) (.lf 250214384 250214384))) (.spC (.spT (.lf 291005620 291005620) (.lf 307587149 316025014)) (.spT (.lf 293235922 293235922) (.lf 310301154 318437462)))) (.spT (.spC (.spT (.lf 208743609 208743609) (.lf 252154496 252154496)) (.spT (.lf 210365059 210365059) (.lf 254178081 254178081))) (.spC (.spT (.lf 295565384 295565384) (.lf 312738855 320641940)) (.spT (.lf 297991104 297991104) (.lf 315498316 323094794))))) (.spC (.spT (.spC (.spT (.lf 212055283 212055283) (.lf 256283012 256283012)) (.spT (.lf 213812742 213812742) (.lf 258467599 258467599))) (.spC (.spT (.lf 300510742 300510742) (.lf 318277865 325878551)) (.spT (.lf 303122455 303122455) (.lf 321086199 328530867)))) (.spT (.spC (.spT (.lf 215636235 215636235) (.lf 260730541 260730541)) (.spT (.lf 217524862 217524862) (.lf 263070890 263070890))) (.spC (.spT (.lf 305824846 305824846) (.lf 323917897 331398193)) (.spT (.lf 308616918 308616918) (.lf 327414558 334259097)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B0a_sub_191_p0 c4_B0a_sub_191_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B0a_sub_191_p2 c4_B0a_sub_191_p3))

private theorem c4_B0a_sub_192_p0 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 391357538 404547177) (.lf 473770843 492454702)) (.spT (.lf 398291038 411009791) (.lf 481734301 499614493))) (.spC (.spT (.lf 555159924 580015020) (.lf 594648287 624149072)) (.spT (.lf 563741163 588527536) (.lf 606377050 633532083)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_192_p1 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 405842943 417443210) (.lf 490868355 507727925)) (.spT (.lf 413402763 424514052) (.lf 500904859 517373420))) (.spC (.spT (.lf 576698355 598726474) (.lf 617718740 644572787)) (.spT (.lf 587493694 608214296) (.lf 629281948 654918815)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_192 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 391357538 404547177) (.lf 473770843 492454702)) (.spT (.lf 398291038 411009791) (.lf 481734301 499614493))) (.spC (.spT (.lf 555159924 580015020) (.lf 594648287 624149072)) (.spT (.lf 563741163 588527536) (.lf 606377050 633532083)))) (.spT (.spC (.spT (.lf 405842943 417443210) (.lf 490868355 507727925)) (.spT (.lf 413402763 424514052) (.lf 500904859 517373420))) (.spC (.spT (.lf 576698355 598726474) (.lf 617718740 644572787)) (.spT (.lf 587493694 608214296) (.lf 629281948 654918815))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B0a_sub_192_p0 c4_B0a_sub_192_p1)

private theorem c4_B0a_sub_193_p0 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 754062174 800472735) (.lf 763003623 807923942)) (.lf 917577633 985519613)) (.spT (.spC (.lf 790253752 831480687) (.lf 790253752 831480687)) (.lf 953754529 1015419060))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_193_p1 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 1071483724 1161587521) (.lf 1219120312 1338304043)) (.spT (.lf 1111846281 1196941520) (.lf 1267690843 1376046465))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_193 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 754062174 800472735) (.lf 763003623 807923942)) (.lf 917577633 985519613)) (.spT (.spC (.lf 790253752 831480687) (.lf 790253752 831480687)) (.lf 953754529 1015419060))) (.spC (.spT (.lf 1071483724 1161587521) (.lf 1219120312 1338304043)) (.spT (.lf 1111846281 1196941520) (.lf 1267690843 1376046465)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0a_sub_193_p0 c4_B0a_sub_193_p1)

private theorem c4_B0a_sub_194_p0 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.spT (.lf 1363456217 1512131218) (.lf 1433448836 1598922066)) (.spT (.lf 1414758163 1554338298) (.lf 1490444814 1641669049))) (.spC (.spT (.lf 1633684664 1862649242) (.lf 1700094610 1942341177)) (.spT (.lf 1700665736 1905284427) (.lf 1769798489 1988243732)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_194_p1 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩
      (.spC (.spT (.lf 1950537782 2272791313) (.lf 2011492088 2356603483)) (.spT (.lf 2028248451 2319417714) (.lf 2091631215 2406569015))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_194_p2 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.lf 2128184306 2517376203) (.lf 2241430514 2680954059)) (.spT (.lf 2212070386 2567707851) (.spC (.lf 2325316594 2718702795) (.lf 2325316594 2718702795)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_194 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.spT (.lf 1363456217 1512131218) (.lf 1433448836 1598922066)) (.spT (.lf 1414758163 1554338298) (.lf 1490444814 1641669049))) (.spC (.spT (.lf 1633684664 1862649242) (.lf 1700094610 1942341177)) (.spT (.lf 1700665736 1905284427) (.lf 1769798489 1988243732)))) (.spT (.spC (.spT (.lf 1950537782 2272791313) (.lf 2011492088 2356603483)) (.spT (.lf 2028248451 2319417714) (.lf 2091631215 2406569015))) (.spC (.spT (.lf 2128184306 2517376203) (.lf 2241430514 2680954059)) (.spT (.lf 2212070386 2567707851) (.spC (.lf 2325316594 2718702795) (.lf 2325316594 2718702795)))))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0a_sub_194_p0 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩) (by decide +kernel) c4_B0a_sub_194_p1 c4_B0a_sub_194_p2))

theorem c4_B0a_bot_s2_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0a_sub_196_p0 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232502588140518386229198192640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15349582 15349582) (.lf 16747069 16808000)) (.spT (.lf 15339274 15339274) (.lf 16730698 16791629))) (.lf 22488709 22488709)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_196_p1 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232502588140518386229198192640, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15329009 15329009) (.lf 16722537 16783492)) (.spT (.lf 15318786 15318786) (.lf 16706191 16767145))) (.lf 22458620 22458620)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_196_p2 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28204138 28204138) (.lf 30978467 31135351)) (.spT (.lf 28166401 28166401) (.lf 30948244 31090016))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_196_p3 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232657330645429058763560583168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15308606 15308606) (.lf 16706226 16767279)) (.spT (.lf 15298469 15298469) (.lf 16698065 16759117))) (.lf 22428780 22428780)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_196_p4 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232657330645429058763560583168, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15288374 15288374) (.lf 16673593 16742819)) (.spT (.lf 15278321 15278321) (.lf 16673593 16734669))) (.lf 22399190 22399190)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_196_p5 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28128979 28128979) (.lf 30906901 31044622)) (.spT (.lf 28091868 28091868) (.lf 30861605 30999326))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_196_p6 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232812073150339731297922973696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15268310 15268310) (.lf 16664070 16717333)) (.spT (.lf 15258340 15258340) (.lf 16647780 16701043))) (.lf 22369845 22369845)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_196_p7 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232812073150339731297922973696, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15248413 15248413) (.lf 16639747 16702534)) (.spT (.lf 15238527 15238527) (.lf 16631618 16694405))) (.lf 22340745 22340745)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_196_p8 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28055065 28055065) (.lf 30827537 30969125)) (.spT (.lf 28018570 28018570) (.lf 30782445 30924034))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_196_p9 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423232966815655250403832285364224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15228682 15228682) (.lf 16616746 16678047)) (.spT (.lf 15218878 15218878) (.lf 16608628 16669929))) (.lf 22311888 22311888)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_196_p10 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232966815655250403832285364224, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15209115 15209115) (.lf 16600499 16653718)) (.spT (.lf 15199394 15199394) (.lf 16584287 16645612))) (.lf 22283272 22283272)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_196_p11 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27982379 27982379) (.lf 30752384 30878896)) (.spT (.lf 27946490 27946490) (.lf 30707403 30848908))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_196 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15349582 15349582) (.lf 16747069 16808000)) (.spT (.lf 15339274 15339274) (.lf 16730698 16791629))) (.lf 22488709 22488709)) (.spT (.spC (.spT (.lf 15329009 15329009) (.lf 16722537 16783492)) (.spT (.lf 15318786 15318786) (.lf 16706191 16767145))) (.lf 22458620 22458620))) (.spC (.spT (.lf 28204138 28204138) (.lf 30978467 31135351)) (.spT (.lf 28166401 28166401) (.lf 30948244 31090016)))) (.spT (.spC (.spT (.spC (.spT (.lf 15308606 15308606) (.lf 16706226 16767279)) (.spT (.lf 15298469 15298469) (.lf 16698065 16759117))) (.lf 22428780 22428780)) (.spT (.spC (.spT (.lf 15288374 15288374) (.lf 16673593 16742819)) (.spT (.lf 15278321 15278321) (.lf 16673593 16734669))) (.lf 22399190 22399190))) (.spC (.spT (.lf 28128979 28128979) (.lf 30906901 31044622)) (.spT (.lf 28091868 28091868) (.lf 30861605 30999326))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15268310 15268310) (.lf 16664070 16717333)) (.spT (.lf 15258340 15258340) (.lf 16647780 16701043))) (.lf 22369845 22369845)) (.spT (.spC (.spT (.lf 15248413 15248413) (.lf 16639747 16702534)) (.spT (.lf 15238527 15238527) (.lf 16631618 16694405))) (.lf 22340745 22340745))) (.spC (.spT (.lf 28055065 28055065) (.lf 30827537 30969125)) (.spT (.lf 28018570 28018570) (.lf 30782445 30924034)))) (.spT (.spC (.spT (.spC (.spT (.lf 15228682 15228682) (.lf 16616746 16678047)) (.spT (.lf 15218878 15218878) (.lf 16608628 16669929))) (.lf 22311888 22311888)) (.spT (.spC (.spT (.lf 15209115 15209115) (.lf 16600499 16653718)) (.spT (.lf 15199394 15199394) (.lf 16584287 16645612))) (.lf 22283272 22283272))) (.spC (.spT (.lf 27982379 27982379) (.lf 30752384 30878896)) (.spT (.lf 27946490 27946490) (.lf 30707403 30848908)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232502588140518386229198192640, 0, true⟩) (by decide +kernel) c4_B0a_sub_196_p0 c4_B0a_sub_196_p1) c4_B0a_sub_196_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232657330645429058763560583168, 0, true⟩) (by decide +kernel) c4_B0a_sub_196_p3 c4_B0a_sub_196_p4) c4_B0a_sub_196_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232812073150339731297922973696, 0, true⟩) (by decide +kernel) c4_B0a_sub_196_p6 c4_B0a_sub_196_p7) c4_B0a_sub_196_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232966815655250403832285364224, 0, true⟩) (by decide +kernel) c4_B0a_sub_196_p9 c4_B0a_sub_196_p10) c4_B0a_sub_196_p11)))

private theorem c4_B0a_sub_197_p0 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233121558160161076366647754752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15189712 15189712) (.lf 16575011 16628326)) (.spT (.lf 15180072 15180072) (.lf 16566910 16620225))) (.lf 22254895 22254895)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_197_p1 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233121558160161076366647754752, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15170472 15170472) (.lf 16550803 16604141)) (.spT (.lf 15160912 15160912) (.lf 16550803 16604141))) (.lf 22226755 22226755)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_197_p2 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27910900 27910900) (.lf 30666766 30804000)) (.spT (.lf 27875609 27875609) (.lf 30636818 30759078))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_197_p3 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233276300665071748901010145280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15151392 15151392) (.lf 16527925 16589212)) (.spT (.lf 15141913 15141913) (.lf 16527925 16589212))) (.lf 22198851 22198851)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_197_p4 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233276300665071748901010145280, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15132473 15132473) (.lf 16511776 16563632)) (.spT (.lf 15123072 15123072) (.lf 16503706 16563632))) (.lf 22171180 22171180)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_197_p5 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27840613 27840613) (.lf 30588033 30729135)) (.spT (.lf 27805911 27805911) (.lf 30558191 30684372))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_197_p6 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233431043169982421435372535808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15113712 15113712) (.lf 16494237 16547814)) (.spT (.lf 15104390 15104390) (.lf 16478113 16531690))) (.lf 22143742 22143742)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_197_p7 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233431043169982421435372535808, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15095108 15095108) (.lf 16470146 16523747)) (.spT (.lf 15085866 15085866) (.lf 16470146 16523747))) (.lf 22116535 22116535)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_197_p8 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27771499 27771499) (.lf 30517318 30654406)) (.spT (.lf 27737377 27737377) (.lf 30487516 30609702))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_197_p9 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233585785674893093969734926336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15076662 15076662) (.lf 16447379 16507528)) (.spT (.lf 15067497 15067497) (.lf 16447379 16499489))) (.lf 22089556 22089556)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_197_p10 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233585785674893093969734926336, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15058370 15058370) (.lf 16431310 16483435)) (.spT (.lf 15049282 15049282) (.lf 16431310 16483435))) (.lf 22062805 22062805)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_197_p11 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27703542 27703542) (.lf 30438969 30565058)) (.spT (.lf 27669992 27669992) (.lf 30409272 30535361))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_197 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15189712 15189712) (.lf 16575011 16628326)) (.spT (.lf 15180072 15180072) (.lf 16566910 16620225))) (.lf 22254895 22254895)) (.spT (.spC (.spT (.lf 15170472 15170472) (.lf 16550803 16604141)) (.spT (.lf 15160912 15160912) (.lf 16550803 16604141))) (.lf 22226755 22226755))) (.spC (.spT (.lf 27910900 27910900) (.lf 30666766 30804000)) (.spT (.lf 27875609 27875609) (.lf 30636818 30759078)))) (.spT (.spC (.spT (.spC (.spT (.lf 15151392 15151392) (.lf 16527925 16589212)) (.spT (.lf 15141913 15141913) (.lf 16527925 16589212))) (.lf 22198851 22198851)) (.spT (.spC (.spT (.lf 15132473 15132473) (.lf 16511776 16563632)) (.spT (.lf 15123072 15123072) (.lf 16503706 16563632))) (.lf 22171180 22171180))) (.spC (.spT (.lf 27840613 27840613) (.lf 30588033 30729135)) (.spT (.lf 27805911 27805911) (.lf 30558191 30684372))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15113712 15113712) (.lf 16494237 16547814)) (.spT (.lf 15104390 15104390) (.lf 16478113 16531690))) (.lf 22143742 22143742)) (.spT (.spC (.spT (.lf 15095108 15095108) (.lf 16470146 16523747)) (.spT (.lf 15085866 15085866) (.lf 16470146 16523747))) (.lf 22116535 22116535))) (.spC (.spT (.lf 27771499 27771499) (.lf 30517318 30654406)) (.spT (.lf 27737377 27737377) (.lf 30487516 30609702)))) (.spT (.spC (.spT (.spC (.spT (.lf 15076662 15076662) (.lf 16447379 16507528)) (.spT (.lf 15067497 15067497) (.lf 16447379 16499489))) (.lf 22089556 22089556)) (.spT (.spC (.spT (.lf 15058370 15058370) (.lf 16431310 16483435)) (.spT (.lf 15049282 15049282) (.lf 16431310 16483435))) (.lf 22062805 22062805))) (.spC (.spT (.lf 27703542 27703542) (.lf 30438969 30565058)) (.spT (.lf 27669992 27669992) (.lf 30409272 30535361)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233121558160161076366647754752, 0, true⟩) (by decide +kernel) c4_B0a_sub_197_p0 c4_B0a_sub_197_p1) c4_B0a_sub_197_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233276300665071748901010145280, 0, true⟩) (by decide +kernel) c4_B0a_sub_197_p3 c4_B0a_sub_197_p4) c4_B0a_sub_197_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233431043169982421435372535808, 0, true⟩) (by decide +kernel) c4_B0a_sub_197_p6 c4_B0a_sub_197_p7) c4_B0a_sub_197_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233585785674893093969734926336, 0, true⟩) (by decide +kernel) c4_B0a_sub_197_p9 c4_B0a_sub_197_p10) c4_B0a_sub_197_p11)))

private theorem c4_B0a_sub_198_p0 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233740528179803766504097316864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15040233 15040233) (.lf 16407311 16465136)) (.spT (.lf 15031222 15031222) (.lf 16407311 16457116))) (.lf 22036280 22036280)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_198_p1 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233740528179803766504097316864, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15022249 15022249) (.lf 16391273 16450480)) (.spT (.lf 15013314 15013314) (.lf 16383266 16442473))) (.lf 22009978 22009978)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_198_p2 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27636726 27636726) (.lf 30379628 30493852)) (.spT (.lf 27603740 27603740) (.lf 30335191 30464228))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_198_p3 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233895270684714439038459707392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15004417 15004417) (.lf 16373939 16434823)) (.spT (.lf 14995558 14995558) (.lf 16365936 16418818))) (.lf 21983900 21983900)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_198_p4 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233895270684714439038459707392, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14986736 14986736) (.lf 16358004 16412238)) (.spT (.lf 14977952 14977952) (.lf 16350013 16404246))) (.lf 21958042 21958042)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_198_p5 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27571033 27571033) (.lf 30294703 30417048)) (.spT (.lf 27538603 27538603) (.lf 30279904 30387449))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_198_p6 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234050013189625111572822097920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14969205 14969205) (.lf 16333979 16386866)) (.spT (.lf 14960496 14960496) (.lf 16326000 16386866))) (.lf 21932403 21932403)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_198_p7 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234050013189625111572822097920, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14951824 14951824) (.lf 16310088 16369632)) (.spT (.lf 14943188 14943188) (.lf 16310088 16361660))) (.lf 21906983 21906983)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_198_p8 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27506449 27506449) (.lf 30235490 30360461)) (.spT (.lf 27474568 27474568) (.lf 30205964 30316171))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_198_p9 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234204755694535784107184488448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14934590 14934590) (.lf 16294152 16351010)) (.spT (.lf 14926028 14926028) (.lf 16294152 16343046))) (.lf 21881779 21881779)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_198_p10 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234204755694535784107184488448, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14917503 14917503) (.lf 16278263 16327173)) (.spT (.lf 14909014 14909014) (.lf 16278263 16327173))) (.lf 21856790 21856790)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_198_p11 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27442959 27442959) (.lf 30161738 30274635)) (.spT (.lf 27411619 27411619) (.lf 30132255 30245152))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_198 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15040233 15040233) (.lf 16407311 16465136)) (.spT (.lf 15031222 15031222) (.lf 16407311 16457116))) (.lf 22036280 22036280)) (.spT (.spC (.spT (.lf 15022249 15022249) (.lf 16391273 16450480)) (.spT (.lf 15013314 15013314) (.lf 16383266 16442473))) (.lf 22009978 22009978))) (.spC (.spT (.lf 27636726 27636726) (.lf 30379628 30493852)) (.spT (.lf 27603740 27603740) (.lf 30335191 30464228)))) (.spT (.spC (.spT (.spC (.spT (.lf 15004417 15004417) (.lf 16373939 16434823)) (.spT (.lf 14995558 14995558) (.lf 16365936 16418818))) (.lf 21983900 21983900)) (.spT (.spC (.spT (.lf 14986736 14986736) (.lf 16358004 16412238)) (.spT (.lf 14977952 14977952) (.lf 16350013 16404246))) (.lf 21958042 21958042))) (.spC (.spT (.lf 27571033 27571033) (.lf 30294703 30417048)) (.spT (.lf 27538603 27538603) (.lf 30279904 30387449))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14969205 14969205) (.lf 16333979 16386866)) (.spT (.lf 14960496 14960496) (.lf 16326000 16386866))) (.lf 21932403 21932403)) (.spT (.spC (.spT (.lf 14951824 14951824) (.lf 16310088 16369632)) (.spT (.lf 14943188 14943188) (.lf 16310088 16361660))) (.lf 21906983 21906983))) (.spC (.spT (.lf 27506449 27506449) (.lf 30235490 30360461)) (.spT (.lf 27474568 27474568) (.lf 30205964 30316171)))) (.spT (.spC (.spT (.spC (.spT (.lf 14934590 14934590) (.lf 16294152 16351010)) (.spT (.lf 14926028 14926028) (.lf 16294152 16343046))) (.lf 21881779 21881779)) (.spT (.spC (.spT (.lf 14917503 14917503) (.lf 16278263 16327173)) (.spT (.lf 14909014 14909014) (.lf 16278263 16327173))) (.lf 21856790 21856790))) (.spC (.spT (.lf 27442959 27442959) (.lf 30161738 30274635)) (.spT (.lf 27411619 27411619) (.lf 30132255 30245152)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233740528179803766504097316864, 0, true⟩) (by decide +kernel) c4_B0a_sub_198_p0 c4_B0a_sub_198_p1) c4_B0a_sub_198_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233895270684714439038459707392, 0, true⟩) (by decide +kernel) c4_B0a_sub_198_p3 c4_B0a_sub_198_p4) c4_B0a_sub_198_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234050013189625111572822097920, 0, true⟩) (by decide +kernel) c4_B0a_sub_198_p6 c4_B0a_sub_198_p7) c4_B0a_sub_198_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234204755694535784107184488448, 0, true⟩) (by decide +kernel) c4_B0a_sub_198_p9 c4_B0a_sub_198_p10) c4_B0a_sub_198_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 205715109 205715109) (.lf 248360365 248360365)) (.spT (.lf 207192846 207192846) (.lf 250214384 250214384))) (.spC (.spT (.lf 291005620 291005620) (.lf 307587149 316025014)) (.spT (.lf 293235922 293235922) (.lf 310301154 318437462)))) (.spT (.spC (.spT (.lf 208743609 208743609) (.lf 252154496 252154496)) (.spT (.lf 210365059 210365059) (.lf 254178081 254178081))) (.spC (.spT (.lf 295565384 295565384) (.lf 312738855 320641940)) (.spT (.lf 297991104 297991104) (.lf 315498316 323094794))))) (.spC (.spT (.spC (.spT (.lf 212055283 212055283) (.lf 256283012 256283012)) (.spT (.lf 213812742 213812742) (.lf 258467599 258467599))) (.spC (.spT (.lf 300510742 300510742) (.lf 318277865 325878551)) (.spT (.lf 303122455 303122455) (.lf 321086199 328530867)))) (.spT (.spC (.spT (.lf 215636235 215636235) (.lf 260730541 260730541)) (.spT (.lf 217524862 217524862) (.lf 263070890 263070890))) (.spC (.spT (.lf 305824846 305824846) (.lf 323917897 331398193)) (.spT (.lf 308616918 308616918) (.lf 327414558 334259097)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 391357538 404547177) (.lf 473770843 492454702)) (.spT (.lf 398291038 411009791) (.lf 481734301 499614493))) (.spC (.spT (.lf 555159924 580015020) (.lf 594648287 624149072)) (.spT (.lf 563741163 588527536) (.lf 606377050 633532083)))) (.spT (.spC (.spT (.lf 405842943 417443210) (.lf 490868355 507727925)) (.spT (.lf 413402763 424514052) (.lf 500904859 517373420))) (.spC (.spT (.lf 576698355 598726474) (.lf 617718740 644572787)) (.spT (.lf 587493694 608214296) (.lf 629281948 654918815))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 754062174 800472735) (.lf 763003623 807923942)) (.lf 917577633 985519613)) (.spT (.spC (.lf 790253752 831480687) (.lf 790253752 831480687)) (.lf 953754529 1015419060))) (.spC (.spT (.lf 1071483724 1161587521) (.lf 1219120312 1338304043)) (.spT (.lf 1111846281 1196941520) (.lf 1267690843 1376046465)))) = true) ∧
    (evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.spT (.lf 1363456217 1512131218) (.lf 1433448836 1598922066)) (.spT (.lf 1414758163 1554338298) (.lf 1490444814 1641669049))) (.spC (.spT (.lf 1633684664 1862649242) (.lf 1700094610 1942341177)) (.spT (.lf 1700665736 1905284427) (.lf 1769798489 1988243732)))) (.spT (.spC (.spT (.lf 1950537782 2272791313) (.lf 2011492088 2356603483)) (.spT (.lf 2028248451 2319417714) (.lf 2091631215 2406569015))) (.spC (.spT (.lf 2128184306 2517376203) (.lf 2241430514 2680954059)) (.spT (.lf 2212070386 2567707851) (.spC (.lf 2325316594 2718702795) (.lf 2325316594 2718702795)))))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true) ∧
    (evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15349582 15349582) (.lf 16747069 16808000)) (.spT (.lf 15339274 15339274) (.lf 16730698 16791629))) (.lf 22488709 22488709)) (.spT (.spC (.spT (.lf 15329009 15329009) (.lf 16722537 16783492)) (.spT (.lf 15318786 15318786) (.lf 16706191 16767145))) (.lf 22458620 22458620))) (.spC (.spT (.lf 28204138 28204138) (.lf 30978467 31135351)) (.spT (.lf 28166401 28166401) (.lf 30948244 31090016)))) (.spT (.spC (.spT (.spC (.spT (.lf 15308606 15308606) (.lf 16706226 16767279)) (.spT (.lf 15298469 15298469) (.lf 16698065 16759117))) (.lf 22428780 22428780)) (.spT (.spC (.spT (.lf 15288374 15288374) (.lf 16673593 16742819)) (.spT (.lf 15278321 15278321) (.lf 16673593 16734669))) (.lf 22399190 22399190))) (.spC (.spT (.lf 28128979 28128979) (.lf 30906901 31044622)) (.spT (.lf 28091868 28091868) (.lf 30861605 30999326))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15268310 15268310) (.lf 16664070 16717333)) (.spT (.lf 15258340 15258340) (.lf 16647780 16701043))) (.lf 22369845 22369845)) (.spT (.spC (.spT (.lf 15248413 15248413) (.lf 16639747 16702534)) (.spT (.lf 15238527 15238527) (.lf 16631618 16694405))) (.lf 22340745 22340745))) (.spC (.spT (.lf 28055065 28055065) (.lf 30827537 30969125)) (.spT (.lf 28018570 28018570) (.lf 30782445 30924034)))) (.spT (.spC (.spT (.spC (.spT (.lf 15228682 15228682) (.lf 16616746 16678047)) (.spT (.lf 15218878 15218878) (.lf 16608628 16669929))) (.lf 22311888 22311888)) (.spT (.spC (.spT (.lf 15209115 15209115) (.lf 16600499 16653718)) (.spT (.lf 15199394 15199394) (.lf 16584287 16645612))) (.lf 22283272 22283272))) (.spC (.spT (.lf 27982379 27982379) (.lf 30752384 30878896)) (.spT (.lf 27946490 27946490) (.lf 30707403 30848908)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15189712 15189712) (.lf 16575011 16628326)) (.spT (.lf 15180072 15180072) (.lf 16566910 16620225))) (.lf 22254895 22254895)) (.spT (.spC (.spT (.lf 15170472 15170472) (.lf 16550803 16604141)) (.spT (.lf 15160912 15160912) (.lf 16550803 16604141))) (.lf 22226755 22226755))) (.spC (.spT (.lf 27910900 27910900) (.lf 30666766 30804000)) (.spT (.lf 27875609 27875609) (.lf 30636818 30759078)))) (.spT (.spC (.spT (.spC (.spT (.lf 15151392 15151392) (.lf 16527925 16589212)) (.spT (.lf 15141913 15141913) (.lf 16527925 16589212))) (.lf 22198851 22198851)) (.spT (.spC (.spT (.lf 15132473 15132473) (.lf 16511776 16563632)) (.spT (.lf 15123072 15123072) (.lf 16503706 16563632))) (.lf 22171180 22171180))) (.spC (.spT (.lf 27840613 27840613) (.lf 30588033 30729135)) (.spT (.lf 27805911 27805911) (.lf 30558191 30684372))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15113712 15113712) (.lf 16494237 16547814)) (.spT (.lf 15104390 15104390) (.lf 16478113 16531690))) (.lf 22143742 22143742)) (.spT (.spC (.spT (.lf 15095108 15095108) (.lf 16470146 16523747)) (.spT (.lf 15085866 15085866) (.lf 16470146 16523747))) (.lf 22116535 22116535))) (.spC (.spT (.lf 27771499 27771499) (.lf 30517318 30654406)) (.spT (.lf 27737377 27737377) (.lf 30487516 30609702)))) (.spT (.spC (.spT (.spC (.spT (.lf 15076662 15076662) (.lf 16447379 16507528)) (.spT (.lf 15067497 15067497) (.lf 16447379 16499489))) (.lf 22089556 22089556)) (.spT (.spC (.spT (.lf 15058370 15058370) (.lf 16431310 16483435)) (.spT (.lf 15049282 15049282) (.lf 16431310 16483435))) (.lf 22062805 22062805))) (.spC (.spT (.lf 27703542 27703542) (.lf 30438969 30565058)) (.spT (.lf 27669992 27669992) (.lf 30409272 30535361)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15040233 15040233) (.lf 16407311 16465136)) (.spT (.lf 15031222 15031222) (.lf 16407311 16457116))) (.lf 22036280 22036280)) (.spT (.spC (.spT (.lf 15022249 15022249) (.lf 16391273 16450480)) (.spT (.lf 15013314 15013314) (.lf 16383266 16442473))) (.lf 22009978 22009978))) (.spC (.spT (.lf 27636726 27636726) (.lf 30379628 30493852)) (.spT (.lf 27603740 27603740) (.lf 30335191 30464228)))) (.spT (.spC (.spT (.spC (.spT (.lf 15004417 15004417) (.lf 16373939 16434823)) (.spT (.lf 14995558 14995558) (.lf 16365936 16418818))) (.lf 21983900 21983900)) (.spT (.spC (.spT (.lf 14986736 14986736) (.lf 16358004 16412238)) (.spT (.lf 14977952 14977952) (.lf 16350013 16404246))) (.lf 21958042 21958042))) (.spC (.spT (.lf 27571033 27571033) (.lf 30294703 30417048)) (.spT (.lf 27538603 27538603) (.lf 30279904 30387449))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14969205 14969205) (.lf 16333979 16386866)) (.spT (.lf 14960496 14960496) (.lf 16326000 16386866))) (.lf 21932403 21932403)) (.spT (.spC (.spT (.lf 14951824 14951824) (.lf 16310088 16369632)) (.spT (.lf 14943188 14943188) (.lf 16310088 16361660))) (.lf 21906983 21906983))) (.spC (.spT (.lf 27506449 27506449) (.lf 30235490 30360461)) (.spT (.lf 27474568 27474568) (.lf 30205964 30316171)))) (.spT (.spC (.spT (.spC (.spT (.lf 14934590 14934590) (.lf 16294152 16351010)) (.spT (.lf 14926028 14926028) (.lf 16294152 16343046))) (.lf 21881779 21881779)) (.spT (.spC (.spT (.lf 14917503 14917503) (.lf 16278263 16327173)) (.spT (.lf 14909014 14909014) (.lf 16278263 16327173))) (.lf 21856790 21856790))) (.spC (.spT (.lf 27442959 27442959) (.lf 30161738 30274635)) (.spT (.lf 27411619 27411619) (.lf 30132255 30245152)))))) = true) :=
  ⟨c4_B0a_sub_191, c4_B0a_sub_192, c4_B0a_sub_193, c4_B0a_sub_194, c4_B0a_bot_s2_0, c4_B0a_sub_196, c4_B0a_sub_197, c4_B0a_sub_198⟩
