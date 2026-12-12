-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P11_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:23:08.441953+00:00
-- url     : https://prove2.me/submissions/389258cc-0faf-420c-a838-86b7713f7bcd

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_177_p0 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40650258 40650258) (.lf 51326220 51326220)) (.spT (.lf 40650756 40650756) (.lf 51349716 51349716))) (.spC (.spT (.lf 40652761 40652761) (.lf 51374929 51374929)) (.spT (.lf 40656249 40656249) (.lf 51401836 51401836)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_177_p1 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40661196 40661196) (.lf 51430410 51430410)) (.spT (.lf 40667580 40667580) (.lf 51460628 51460628))) (.spC (.spT (.lf 40675380 40675380) (.lf 51492468 51492468)) (.spT (.lf 40684575 40684575) (.lf 51525907 51525907)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_177_p2 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40695144 40695144) (.lf 51560923 51560923)) (.spT (.lf 40707067 40707067) (.lf 51597496 51597496))) (.spC (.spT (.lf 40720327 40720327) (.lf 51635607 51635607)) (.spT (.lf 40734905 40734905) (.lf 51675235 51675235)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_177_p3 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40750782 40750782) (.lf 51716363 51716363)) (.spT (.lf 40767943 40767943) (.lf 51758972 51758972))) (.spC (.spT (.lf 40786371 40786371) (.lf 51803045 51803045)) (.spT (.lf 40806049 40806049) (.lf 51848567 51848567)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_177_p4 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40826963 40826963) (.lf 51895520 51895520)) (.spT (.lf 40849097 40849097) (.lf 51943889 51943889))) (.spC (.spT (.lf 40872438 40872438) (.lf 51993660 51993660)) (.spT (.lf 40896971 40896971) (.lf 52044817 52044817)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_177_p5 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40922683 40922683) (.lf 52097348 52097348)) (.spT (.lf 40949561 40949561) (.lf 52151239 52151239))) (.spC (.spT (.lf 40977593 40977593) (.lf 52206477 52206477)) (.spT (.lf 41006767 41006767) (.lf 52263050 52263050)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_177_p6 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41037070 41037070) (.lf 52320946 52320946)) (.spT (.lf 41068493 41068493) (.lf 52380154 52380154))) (.spC (.spT (.lf 41101023 41101023) (.lf 52440663 52440663)) (.spT (.lf 41134651 41134651) (.lf 52502461 52502461)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_177_p7 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41169367 41169367) (.lf 52565540 52565540)) (.spT (.lf 41205161 41205161) (.lf 52629889 52629889))) (.spC (.spT (.lf 41242023 41242023) (.lf 52695500 52695500)) (.spT (.lf 41279945 41279945) (.lf 52762362 52762362)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_177 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40650258 40650258) (.lf 51326220 51326220)) (.spT (.lf 40650756 40650756) (.lf 51349716 51349716))) (.spC (.spT (.lf 40652761 40652761) (.lf 51374929 51374929)) (.spT (.lf 40656249 40656249) (.lf 51401836 51401836)))) (.spC (.spC (.spT (.lf 40661196 40661196) (.lf 51430410 51430410)) (.spT (.lf 40667580 40667580) (.lf 51460628 51460628))) (.spC (.spT (.lf 40675380 40675380) (.lf 51492468 51492468)) (.spT (.lf 40684575 40684575) (.lf 51525907 51525907))))) (.spC (.spC (.spC (.spT (.lf 40695144 40695144) (.lf 51560923 51560923)) (.spT (.lf 40707067 40707067) (.lf 51597496 51597496))) (.spC (.spT (.lf 40720327 40720327) (.lf 51635607 51635607)) (.spT (.lf 40734905 40734905) (.lf 51675235 51675235)))) (.spC (.spC (.spT (.lf 40750782 40750782) (.lf 51716363 51716363)) (.spT (.lf 40767943 40767943) (.lf 51758972 51758972))) (.spC (.spT (.lf 40786371 40786371) (.lf 51803045 51803045)) (.spT (.lf 40806049 40806049) (.lf 51848567 51848567)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40826963 40826963) (.lf 51895520 51895520)) (.spT (.lf 40849097 40849097) (.lf 51943889 51943889))) (.spC (.spT (.lf 40872438 40872438) (.lf 51993660 51993660)) (.spT (.lf 40896971 40896971) (.lf 52044817 52044817)))) (.spC (.spC (.spT (.lf 40922683 40922683) (.lf 52097348 52097348)) (.spT (.lf 40949561 40949561) (.lf 52151239 52151239))) (.spC (.spT (.lf 40977593 40977593) (.lf 52206477 52206477)) (.spT (.lf 41006767 41006767) (.lf 52263050 52263050))))) (.spC (.spC (.spC (.spT (.lf 41037070 41037070) (.lf 52320946 52320946)) (.spT (.lf 41068493 41068493) (.lf 52380154 52380154))) (.spC (.spT (.lf 41101023 41101023) (.lf 52440663 52440663)) (.spT (.lf 41134651 41134651) (.lf 52502461 52502461)))) (.spC (.spC (.spT (.lf 41169367 41169367) (.lf 52565540 52565540)) (.spT (.lf 41205161 41205161) (.lf 52629889 52629889))) (.spC (.spT (.lf 41242023 41242023) (.lf 52695500 52695500)) (.spT (.lf 41279945 41279945) (.lf 52762362 52762362))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B0b_sub_177_p0 c4_B0b_sub_177_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B0b_sub_177_p2 c4_B0b_sub_177_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B0b_sub_177_p4 c4_B0b_sub_177_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B0b_sub_177_p6 c4_B0b_sub_177_p7)))

private theorem c4_B0b_sub_178_p0 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62002182 62002182) (.lf 66846847 67788381)) (.spT (.lf 62048675 62048675) (.lf 66912159 67821037))) (.lf 88743770 88743770)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_178_p1 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62097097 62097097) (.lf 66977471 67885926)) (.spT (.lf 62147422 62147422) (.lf 67042911 67951366))) (.lf 88956652 88956652)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_178_p2 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62199624 62199624) (.lf 67108591 67978372)) (.spT (.lf 62253676 62253676) (.lf 67174191 68076772))) (.lf 89179183 89179183)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_178_p3 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62309556 62309556) (.lf 67239711 68121011)) (.spT (.lf 62367238 62367238) (.lf 67338351 68219651))) (.lf 89411134 89411134)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_178_p4 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62426702 62426702) (.lf 67403377 68284100)) (.spT (.lf 62487925 62487925) (.lf 67469297 68350020))) (.lf 89652292 89652292)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_178_p5 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62550886 62550886) (.lf 67547236 68404841)) (.spT (.lf 62615565 62615565) (.lf 67613200 68470805))) (.lf 89902462 89902462)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_178_p6 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62681943 62681943) (.lf 67712179 68569335)) (.spT (.lf 62750000 62750000) (.lf 67811415 68635493))) (.lf 90161462 90161462)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_178_p7 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62819720 62819720) (.lf 67877654 68701275)) (.spT (.lf 62891084 62891084) (.lf 67977132 68800754))) (.lf 90429127 90429127)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_178_p8 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62964077 62964077) (.lf 68075723 68892741)) (.spT (.lf 63038681 63038681) (.lf 68142268 68959286))) (.lf 90705303 90705303)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_178_p9 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63114881 63114881) (.lf 68242184 69048003)) (.spT (.lf 63192664 63192664) (.lf 68342295 69148113))) (.lf 90989850 90989850)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_178_p10 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63272014 63272014) (.lf 68408628 69214037)) (.spT (.lf 63352917 63352917) (.lf 68542500 69314441))) (.lf 91282641 91282641)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_178_p11 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63435362 63435362) (.lf 68642904 69403451)) (.spT (.lf 63519334 63519334) (.lf 68743603 69504150))) (.lf 91583558 91583558)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_178_p12 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63604823 63604823) (.lf 68822509 69598390)) (.spT (.lf 63691816 63691816) (.lf 68956928 69699204))) (.lf 91892494 91892494)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_178_p13 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63780302 63780302) (.lf 69058202 69799828)) (.spT (.lf 63870271 63870271) (.lf 69125642 69900988))) (.lf 92209354 92209354)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_178_p14 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63961713 63961713) (.lf 69260918 69996297)) (.spT (.lf 64054618 64054618) (.lf 69362424 70097803))) (.lf 92534050 92534050)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_178_p15 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64148976 64148976) (.lf 69497997 70198885)) (.spT (.lf 64244780 64244780) (.lf 69599851 70300739))) (.lf 92866506 92866506)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_178 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 62002182 62002182) (.lf 66846847 67788381)) (.spT (.lf 62048675 62048675) (.lf 66912159 67821037))) (.lf 88743770 88743770)) (.spT (.spC (.spT (.lf 62097097 62097097) (.lf 66977471 67885926)) (.spT (.lf 62147422 62147422) (.lf 67042911 67951366))) (.lf 88956652 88956652))) (.spC (.spT (.spC (.spT (.lf 62199624 62199624) (.lf 67108591 67978372)) (.spT (.lf 62253676 62253676) (.lf 67174191 68076772))) (.lf 89179183 89179183)) (.spT (.spC (.spT (.lf 62309556 62309556) (.lf 67239711 68121011)) (.spT (.lf 62367238 62367238) (.lf 67338351 68219651))) (.lf 89411134 89411134)))) (.spC (.spC (.spT (.spC (.spT (.lf 62426702 62426702) (.lf 67403377 68284100)) (.spT (.lf 62487925 62487925) (.lf 67469297 68350020))) (.lf 89652292 89652292)) (.spT (.spC (.spT (.lf 62550886 62550886) (.lf 67547236 68404841)) (.spT (.lf 62615565 62615565) (.lf 67613200 68470805))) (.lf 89902462 89902462))) (.spC (.spT (.spC (.spT (.lf 62681943 62681943) (.lf 67712179 68569335)) (.spT (.lf 62750000 62750000) (.lf 67811415 68635493))) (.lf 90161462 90161462)) (.spT (.spC (.spT (.lf 62819720 62819720) (.lf 67877654 68701275)) (.spT (.lf 62891084 62891084) (.lf 67977132 68800754))) (.lf 90429127 90429127))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 62964077 62964077) (.lf 68075723 68892741)) (.spT (.lf 63038681 63038681) (.lf 68142268 68959286))) (.lf 90705303 90705303)) (.spT (.spC (.spT (.lf 63114881 63114881) (.lf 68242184 69048003)) (.spT (.lf 63192664 63192664) (.lf 68342295 69148113))) (.lf 90989850 90989850))) (.spC (.spT (.spC (.spT (.lf 63272014 63272014) (.lf 68408628 69214037)) (.spT (.lf 63352917 63352917) (.lf 68542500 69314441))) (.lf 91282641 91282641)) (.spT (.spC (.spT (.lf 63435362 63435362) (.lf 68642904 69403451)) (.spT (.lf 63519334 63519334) (.lf 68743603 69504150))) (.lf 91583558 91583558)))) (.spC (.spC (.spT (.spC (.spT (.lf 63604823 63604823) (.lf 68822509 69598390)) (.spT (.lf 63691816 63691816) (.lf 68956928 69699204))) (.lf 91892494 91892494)) (.spT (.spC (.spT (.lf 63780302 63780302) (.lf 69058202 69799828)) (.spT (.lf 63870271 63870271) (.lf 69125642 69900988))) (.lf 92209354 92209354))) (.spC (.spT (.spC (.spT (.lf 63961713 63961713) (.lf 69260918 69996297)) (.spT (.lf 64054618 64054618) (.lf 69362424 70097803))) (.lf 92534050 92534050)) (.spT (.spC (.spT (.lf 64148976 64148976) (.lf 69497997 70198885)) (.spT (.lf 64244780 64244780) (.lf 69599851 70300739))) (.lf 92866506 92866506)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) c4_B0b_sub_178_p0 c4_B0b_sub_178_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) c4_B0b_sub_178_p2 c4_B0b_sub_178_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) c4_B0b_sub_178_p4 c4_B0b_sub_178_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) c4_B0b_sub_178_p6 c4_B0b_sub_178_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) c4_B0b_sub_178_p8 c4_B0b_sub_178_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) c4_B0b_sub_178_p10 c4_B0b_sub_178_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) c4_B0b_sub_178_p12 c4_B0b_sub_178_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) c4_B0b_sub_178_p14 c4_B0b_sub_178_p15))))

private theorem c4_B0b_sub_179_p0 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110118638 110118638) (.lf 119707164 121789986)) (.spT (.lf 110424354 110424354) (.lf 120058900 122141721))) (.spC (.lf 161914296 165098575) (.lf 161914296 165098575))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_179_p1 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110741393 110741393) (.lf 120410261 122489577)) (.spT (.lf 111069502 111069502) (.lf 120823231 122843551))) (.lf 162945092 166132878)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_179_p2 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111408450 111408450) (.lf 121194033 123200304)) (.spT (.lf 111758021 111758021) (.lf 121609081 123615352))) (.lf 166096065 166096065)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_179_p3 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 112118021 112118021) (.lf 122025757 123968497)) (.spT (.lf 112488270 112488270) (.lf 122443654 124386393))) (.lf 167321010 167321010)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_179_p4 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 112868603 112868603) (.lf 122938230 124837845)) (.spT (.lf 113258870 113258870) (.lf 123418458 125258044))) (.lf 168602416 168602416)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_179_p5 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113658936 113658936) (.lf 123884335 125664980)) (.spT (.lf 114068678 114068678) (.lf 124309012 126150325))) (.lf 169938891 169938891)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_179_p6 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 114487984 114487984) (.lf 124811989 126560429)) (.spT (.lf 114916756 114916756) (.lf 125300013 127048452))) (.lf 171329325 171329325)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_179_p7 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 115354904 115354904) (.lf 125852599 127552384)) (.spT (.lf 115802352 115802352) (.lf 126344692 128044476))) (.lf 172772863 172772863)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_179 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 110118638 110118638) (.lf 119707164 121789986)) (.spT (.lf 110424354 110424354) (.lf 120058900 122141721))) (.spC (.lf 161914296 165098575) (.lf 161914296 165098575))) (.spT (.spC (.spT (.lf 110741393 110741393) (.lf 120410261 122489577)) (.spT (.lf 111069502 111069502) (.lf 120823231 122843551))) (.lf 162945092 166132878))) (.spC (.spT (.spC (.spT (.lf 111408450 111408450) (.lf 121194033 123200304)) (.spT (.lf 111758021 111758021) (.lf 121609081 123615352))) (.lf 166096065 166096065)) (.spT (.spC (.spT (.lf 112118021 112118021) (.lf 122025757 123968497)) (.spT (.lf 112488270 112488270) (.lf 122443654 124386393))) (.lf 167321010 167321010)))) (.spC (.spC (.spT (.spC (.spT (.lf 112868603 112868603) (.lf 122938230 124837845)) (.spT (.lf 113258870 113258870) (.lf 123418458 125258044))) (.lf 168602416 168602416)) (.spT (.spC (.spT (.lf 113658936 113658936) (.lf 123884335 125664980)) (.spT (.lf 114068678 114068678) (.lf 124309012 126150325))) (.lf 169938891 169938891))) (.spC (.spT (.spC (.spT (.lf 114487984 114487984) (.lf 124811989 126560429)) (.spT (.lf 114916756 114916756) (.lf 125300013 127048452))) (.lf 171329325 171329325)) (.spT (.spC (.spT (.lf 115354904 115354904) (.lf 125852599 127552384)) (.spT (.lf 115802352 115802352) (.lf 126344692 128044476))) (.lf 172772863 172772863))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B0b_sub_179_p0 c4_B0b_sub_179_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B0b_sub_179_p2 c4_B0b_sub_179_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B0b_sub_179_p4 c4_B0b_sub_179_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B0b_sub_179_p6 c4_B0b_sub_179_p7)))

private theorem c4_B0b_sub_180_p0 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 206664899 206664899) (.lf 249507048 249507048)) (.spT (.lf 208149459 208149459) (.lf 226588026 232210484))) (.spC (.spT (.lf 292349197 292349197) (.lf 308243024 318088101)) (.lf 309451820 319145798))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_180_p1 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 209707381 209707381) (.lf 228251182 233781483)) (.spT (.lf 211336318 211336318) (.lf 230269120 235575205))) (.spC (.lf 313249544 322736830) (.lf 314632205 323965862))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_180_p2 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 213034345 213034345) (.lf 232181314 237546508)) (.spT (.lf 214799919 214799919) (.lf 234348036 239371116))) (.spC (.lf 318711851 328031417) (.lf 320590309 329283723))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_180_p3 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 216631831 216631831) (.lf 236443663 241433455)) (.spT (.lf 218529178 218529178) (.lf 238761738 243635626))) (.spC (.lf 324677885 333494114) (.lf 326591507 334769863))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_180 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 206664899 206664899) (.lf 249507048 249507048)) (.spT (.lf 208149459 208149459) (.lf 226588026 232210484))) (.spC (.spT (.lf 292349197 292349197) (.lf 308243024 318088101)) (.lf 309451820 319145798))) (.spT (.spC (.spT (.lf 209707381 209707381) (.lf 228251182 233781483)) (.spT (.lf 211336318 211336318) (.lf 230269120 235575205))) (.spC (.lf 313249544 322736830) (.lf 314632205 323965862)))) (.spC (.spT (.spC (.spT (.lf 213034345 213034345) (.lf 232181314 237546508)) (.spT (.lf 214799919 214799919) (.lf 234348036 239371116))) (.spC (.lf 318711851 328031417) (.lf 320590309 329283723))) (.spT (.spC (.spT (.lf 216631831 216631831) (.lf 236443663 241433455)) (.spT (.lf 218529178 218529178) (.lf 238761738 243635626))) (.spC (.lf 324677885 333494114) (.lf 326591507 334769863))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B0b_sub_180_p0 c4_B0b_sub_180_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B0b_sub_180_p2 c4_B0b_sub_180_p3))

private theorem c4_B0b_sub_181_p0 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 391984949 407220363) (.lf 474107066 495268818)) (.spT (.lf 398929564 413266695) (.lf 482506600 502875063))) (.spC (.spT (.lf 556049937 583983531) (.lf 595601606 628188337)) (.spT (.lf 567017391 593097072) (.lf 607349172 638173769)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_181_p1 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 406391152 420120102) (.lf 492409150 511404507)) (.spT (.lf 414892639 427686780) (.lf 501626661 519785793))) (.spC (.spT (.lf 577622897 602137604) (.lf 618709045 648057416)) (.lf 624195135 652324375))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_181 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 391984949 407220363) (.lf 474107066 495268818)) (.spT (.lf 398929564 413266695) (.lf 482506600 502875063))) (.spC (.spT (.lf 556049937 583983531) (.lf 595601606 628188337)) (.spT (.lf 567017391 593097072) (.lf 607349172 638173769)))) (.spT (.spC (.spT (.lf 406391152 420120102) (.lf 492409150 511404507)) (.spT (.lf 414892639 427686780) (.lf 501626661 519785793))) (.spC (.spT (.lf 577622897 602137604) (.lf 618709045 648057416)) (.lf 624195135 652324375)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B0b_sub_181_p0 c4_B0b_sub_181_p1)

private theorem c4_B0b_sub_182_p0 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 762764930 811731210) (.lf 762764930 811731210)) (.lf 918598625 988889516)) (.spT (.spC (.lf 791448263 836643688) (.lf 791448263 836643688)) (.lf 955196180 1020860094))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_182_p1 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 1072661305 1168486041) (.lf 1220460149 1344277090)) (.spT (.lf 1114204295 1202726039) (.lf 1267727225 1381836124))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_182 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 762764930 811731210) (.lf 762764930 811731210)) (.lf 918598625 988889516)) (.spT (.spC (.lf 791448263 836643688) (.lf 791448263 836643688)) (.lf 955196180 1020860094))) (.spC (.spT (.lf 1072661305 1168486041) (.lf 1220460149 1344277090)) (.spT (.lf 1114204295 1202726039) (.lf 1267727225 1381836124)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0b_sub_182_p0 c4_B0b_sub_182_p1)

private theorem c4_B0b_sub_183_p0 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.spT (.lf 1363370774 1518620976) (.lf 1430421796 1605228546)) (.spT (.lf 1417721215 1560807244) (.lf 1490499512 1648141200))) (.spC (.lf 1706187557 1952539848) (.lf 1770764377 1996723988))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_183_p1 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1949729372 2287222093) (.spT (.lf 2027407833 2326061324) (.lf 2090764327 2413176504))) (.spC (.spT (.lf 2185913900 2607782128) (.lf 2236245548 2687473904)) (.spT (.lf 2265605676 2649725168) (.lf 2324325932 2727319792)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_183 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.spT (.lf 1363370774 1518620976) (.lf 1430421796 1605228546)) (.spT (.lf 1417721215 1560807244) (.lf 1490499512 1648141200))) (.spC (.lf 1706187557 1952539848) (.lf 1770764377 1996723988))) (.spT (.spC (.lf 1949729372 2287222093) (.spT (.lf 2027407833 2326061324) (.lf 2090764327 2413176504))) (.spC (.spT (.lf 2185913900 2607782128) (.lf 2236245548 2687473904)) (.spT (.lf 2265605676 2649725168) (.lf 2324325932 2727319792))))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0b_sub_183_p0 c4_B0b_sub_183_p1)

theorem c4_B0b_bot_s2_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40650258 40650258) (.lf 51326220 51326220)) (.spT (.lf 40650756 40650756) (.lf 51349716 51349716))) (.spC (.spT (.lf 40652761 40652761) (.lf 51374929 51374929)) (.spT (.lf 40656249 40656249) (.lf 51401836 51401836)))) (.spC (.spC (.spT (.lf 40661196 40661196) (.lf 51430410 51430410)) (.spT (.lf 40667580 40667580) (.lf 51460628 51460628))) (.spC (.spT (.lf 40675380 40675380) (.lf 51492468 51492468)) (.spT (.lf 40684575 40684575) (.lf 51525907 51525907))))) (.spC (.spC (.spC (.spT (.lf 40695144 40695144) (.lf 51560923 51560923)) (.spT (.lf 40707067 40707067) (.lf 51597496 51597496))) (.spC (.spT (.lf 40720327 40720327) (.lf 51635607 51635607)) (.spT (.lf 40734905 40734905) (.lf 51675235 51675235)))) (.spC (.spC (.spT (.lf 40750782 40750782) (.lf 51716363 51716363)) (.spT (.lf 40767943 40767943) (.lf 51758972 51758972))) (.spC (.spT (.lf 40786371 40786371) (.lf 51803045 51803045)) (.spT (.lf 40806049 40806049) (.lf 51848567 51848567)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40826963 40826963) (.lf 51895520 51895520)) (.spT (.lf 40849097 40849097) (.lf 51943889 51943889))) (.spC (.spT (.lf 40872438 40872438) (.lf 51993660 51993660)) (.spT (.lf 40896971 40896971) (.lf 52044817 52044817)))) (.spC (.spC (.spT (.lf 40922683 40922683) (.lf 52097348 52097348)) (.spT (.lf 40949561 40949561) (.lf 52151239 52151239))) (.spC (.spT (.lf 40977593 40977593) (.lf 52206477 52206477)) (.spT (.lf 41006767 41006767) (.lf 52263050 52263050))))) (.spC (.spC (.spC (.spT (.lf 41037070 41037070) (.lf 52320946 52320946)) (.spT (.lf 41068493 41068493) (.lf 52380154 52380154))) (.spC (.spT (.lf 41101023 41101023) (.lf 52440663 52440663)) (.spT (.lf 41134651 41134651) (.lf 52502461 52502461)))) (.spC (.spC (.spT (.lf 41169367 41169367) (.lf 52565540 52565540)) (.spT (.lf 41205161 41205161) (.lf 52629889 52629889))) (.spC (.spT (.lf 41242023 41242023) (.lf 52695500 52695500)) (.spT (.lf 41279945 41279945) (.lf 52762362 52762362))))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 62002182 62002182) (.lf 66846847 67788381)) (.spT (.lf 62048675 62048675) (.lf 66912159 67821037))) (.lf 88743770 88743770)) (.spT (.spC (.spT (.lf 62097097 62097097) (.lf 66977471 67885926)) (.spT (.lf 62147422 62147422) (.lf 67042911 67951366))) (.lf 88956652 88956652))) (.spC (.spT (.spC (.spT (.lf 62199624 62199624) (.lf 67108591 67978372)) (.spT (.lf 62253676 62253676) (.lf 67174191 68076772))) (.lf 89179183 89179183)) (.spT (.spC (.spT (.lf 62309556 62309556) (.lf 67239711 68121011)) (.spT (.lf 62367238 62367238) (.lf 67338351 68219651))) (.lf 89411134 89411134)))) (.spC (.spC (.spT (.spC (.spT (.lf 62426702 62426702) (.lf 67403377 68284100)) (.spT (.lf 62487925 62487925) (.lf 67469297 68350020))) (.lf 89652292 89652292)) (.spT (.spC (.spT (.lf 62550886 62550886) (.lf 67547236 68404841)) (.spT (.lf 62615565 62615565) (.lf 67613200 68470805))) (.lf 89902462 89902462))) (.spC (.spT (.spC (.spT (.lf 62681943 62681943) (.lf 67712179 68569335)) (.spT (.lf 62750000 62750000) (.lf 67811415 68635493))) (.lf 90161462 90161462)) (.spT (.spC (.spT (.lf 62819720 62819720) (.lf 67877654 68701275)) (.spT (.lf 62891084 62891084) (.lf 67977132 68800754))) (.lf 90429127 90429127))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 62964077 62964077) (.lf 68075723 68892741)) (.spT (.lf 63038681 63038681) (.lf 68142268 68959286))) (.lf 90705303 90705303)) (.spT (.spC (.spT (.lf 63114881 63114881) (.lf 68242184 69048003)) (.spT (.lf 63192664 63192664) (.lf 68342295 69148113))) (.lf 90989850 90989850))) (.spC (.spT (.spC (.spT (.lf 63272014 63272014) (.lf 68408628 69214037)) (.spT (.lf 63352917 63352917) (.lf 68542500 69314441))) (.lf 91282641 91282641)) (.spT (.spC (.spT (.lf 63435362 63435362) (.lf 68642904 69403451)) (.spT (.lf 63519334 63519334) (.lf 68743603 69504150))) (.lf 91583558 91583558)))) (.spC (.spC (.spT (.spC (.spT (.lf 63604823 63604823) (.lf 68822509 69598390)) (.spT (.lf 63691816 63691816) (.lf 68956928 69699204))) (.lf 91892494 91892494)) (.spT (.spC (.spT (.lf 63780302 63780302) (.lf 69058202 69799828)) (.spT (.lf 63870271 63870271) (.lf 69125642 69900988))) (.lf 92209354 92209354))) (.spC (.spT (.spC (.spT (.lf 63961713 63961713) (.lf 69260918 69996297)) (.spT (.lf 64054618 64054618) (.lf 69362424 70097803))) (.lf 92534050 92534050)) (.spT (.spC (.spT (.lf 64148976 64148976) (.lf 69497997 70198885)) (.spT (.lf 64244780 64244780) (.lf 69599851 70300739))) (.lf 92866506 92866506)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 110118638 110118638) (.lf 119707164 121789986)) (.spT (.lf 110424354 110424354) (.lf 120058900 122141721))) (.spC (.lf 161914296 165098575) (.lf 161914296 165098575))) (.spT (.spC (.spT (.lf 110741393 110741393) (.lf 120410261 122489577)) (.spT (.lf 111069502 111069502) (.lf 120823231 122843551))) (.lf 162945092 166132878))) (.spC (.spT (.spC (.spT (.lf 111408450 111408450) (.lf 121194033 123200304)) (.spT (.lf 111758021 111758021) (.lf 121609081 123615352))) (.lf 166096065 166096065)) (.spT (.spC (.spT (.lf 112118021 112118021) (.lf 122025757 123968497)) (.spT (.lf 112488270 112488270) (.lf 122443654 124386393))) (.lf 167321010 167321010)))) (.spC (.spC (.spT (.spC (.spT (.lf 112868603 112868603) (.lf 122938230 124837845)) (.spT (.lf 113258870 113258870) (.lf 123418458 125258044))) (.lf 168602416 168602416)) (.spT (.spC (.spT (.lf 113658936 113658936) (.lf 123884335 125664980)) (.spT (.lf 114068678 114068678) (.lf 124309012 126150325))) (.lf 169938891 169938891))) (.spC (.spT (.spC (.spT (.lf 114487984 114487984) (.lf 124811989 126560429)) (.spT (.lf 114916756 114916756) (.lf 125300013 127048452))) (.lf 171329325 171329325)) (.spT (.spC (.spT (.lf 115354904 115354904) (.lf 125852599 127552384)) (.spT (.lf 115802352 115802352) (.lf 126344692 128044476))) (.lf 172772863 172772863))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 206664899 206664899) (.lf 249507048 249507048)) (.spT (.lf 208149459 208149459) (.lf 226588026 232210484))) (.spC (.spT (.lf 292349197 292349197) (.lf 308243024 318088101)) (.lf 309451820 319145798))) (.spT (.spC (.spT (.lf 209707381 209707381) (.lf 228251182 233781483)) (.spT (.lf 211336318 211336318) (.lf 230269120 235575205))) (.spC (.lf 313249544 322736830) (.lf 314632205 323965862)))) (.spC (.spT (.spC (.spT (.lf 213034345 213034345) (.lf 232181314 237546508)) (.spT (.lf 214799919 214799919) (.lf 234348036 239371116))) (.spC (.lf 318711851 328031417) (.lf 320590309 329283723))) (.spT (.spC (.spT (.lf 216631831 216631831) (.lf 236443663 241433455)) (.spT (.lf 218529178 218529178) (.lf 238761738 243635626))) (.spC (.lf 324677885 333494114) (.lf 326591507 334769863))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 391984949 407220363) (.lf 474107066 495268818)) (.spT (.lf 398929564 413266695) (.lf 482506600 502875063))) (.spC (.spT (.lf 556049937 583983531) (.lf 595601606 628188337)) (.spT (.lf 567017391 593097072) (.lf 607349172 638173769)))) (.spT (.spC (.spT (.lf 406391152 420120102) (.lf 492409150 511404507)) (.spT (.lf 414892639 427686780) (.lf 501626661 519785793))) (.spC (.spT (.lf 577622897 602137604) (.lf 618709045 648057416)) (.lf 624195135 652324375)))) = true) ∧
    (evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 762764930 811731210) (.lf 762764930 811731210)) (.lf 918598625 988889516)) (.spT (.spC (.lf 791448263 836643688) (.lf 791448263 836643688)) (.lf 955196180 1020860094))) (.spC (.spT (.lf 1072661305 1168486041) (.lf 1220460149 1344277090)) (.spT (.lf 1114204295 1202726039) (.lf 1267727225 1381836124)))) = true) ∧
    (evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.spT (.lf 1363370774 1518620976) (.lf 1430421796 1605228546)) (.spT (.lf 1417721215 1560807244) (.lf 1490499512 1648141200))) (.spC (.lf 1706187557 1952539848) (.lf 1770764377 1996723988))) (.spT (.spC (.lf 1949729372 2287222093) (.spT (.lf 2027407833 2326061324) (.lf 2090764327 2413176504))) (.spC (.spT (.lf 2185913900 2607782128) (.lf 2236245548 2687473904)) (.spT (.lf 2265605676 2649725168) (.lf 2324325932 2727319792))))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true) :=
  ⟨c4_B0b_sub_177, c4_B0b_sub_178, c4_B0b_sub_179, c4_B0b_sub_180, c4_B0b_sub_181, c4_B0b_sub_182, c4_B0b_sub_183, c4_B0b_bot_s2_0⟩
