-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B10_P03_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:45:42.597932+00:00
-- url     : https://prove2.me/submissions/e8b6b866-c6b7-4062-bf3c-cf58fe8eb035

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
import Definitions.hex_9e.hex_51.Def_YuHalf_Cert_Data_C4_B10_Base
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

private theorem c4_B10_sub_83_p0 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37225184 47583164) (.lf 42073497 53828448)) (.spT (.lf 37197444 47532903) (.lf 42135158 53787341))) (.spC (.spT (.lf 37316110 47485694) (.lf 42176265 53746233)) (.spT (.lf 37288329 47435286) (.lf 42238107 53705005)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_83_p1 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37342854 47384850) (.lf 42299870 53663737)) (.spT (.lf 37397608 47334294) (.lf 42361893 53622388))) (.spC (.spT (.lf 37452471 47283620) (.lf 42424037 53580938)) (.spT (.lf 37525691 47250573) (.lf 42506978 53560203)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_83_p2 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37580558 47199955) (.lf 42569128 53518810)) (.spT (.lf 37594003 47169898) (.lf 42631516 53498014))) (.spC (.spT (.lf 37625831 47115846) (.lf 42714913 53456341)) (.spT (.lf 37680974 47085686) (.lf 42777514 53435474)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_83_p3 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37754499 47052531) (.lf 42860983 53414708)) (.spT (.lf 37809830 47022269) (.lf 42923798 53393770))) (.spC (.spT (.lf 37799795 46988815) (.lf 43007767 53372780)) (.spT (.lf 37939316 46958449) (.lf 43070798 53351770)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_83_p4 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37927950 46924519) (.lf 43153579 53330129)) (.spT (.lf 38002100 46890905) (.lf 43237945 53309037))) (.spC (.spT (.lf 38057840 46860316) (.lf 43301365 53287863)) (.spT (.lf 38132245 46847750) (.lf 43386021 53287863)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_83_p5 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38206695 46814023) (.lf 43470729 53266709)) (.spT (.lf 38281391 46801408) (.lf 43555716 53266709))) (.spC (.spT (.lf 38356232 46788726) (.lf 43640869 53266668)) (.spT (.lf 38431220 46754732) (.lf 43726188 53245338)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_83_p6 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38506365 46741748) (.lf 43811686 53245046)) (.spT (.lf 38581646 46729034) (.lf 43897340 53245046))) (.spC (.spT (.lf 38657075 46716295) (.lf 43983161 53245046)) (.spT (.lf 38732651 46703531) (.lf 44069149 53245046)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_83_p7 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38827251 46860120) (.lf 44176784 53245046)) (.spT (.lf 38903160 46847637) (.lf 44263151 53245046))) (.spC (.spT (.lf 38979217 46835130) (.lf 44349687 53245046)) (.spT (.lf 39055423 46822598) (.lf 44436392 53245046)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_83 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 37225184 47583164) (.lf 42073497 53828448)) (.spT (.lf 37197444 47532903) (.lf 42135158 53787341))) (.spC (.spT (.lf 37316110 47485694) (.lf 42176265 53746233)) (.spT (.lf 37288329 47435286) (.lf 42238107 53705005)))) (.spC (.spC (.spT (.lf 37342854 47384850) (.lf 42299870 53663737)) (.spT (.lf 37397608 47334294) (.lf 42361893 53622388))) (.spC (.spT (.lf 37452471 47283620) (.lf 42424037 53580938)) (.spT (.lf 37525691 47250573) (.lf 42506978 53560203))))) (.spC (.spC (.spC (.spT (.lf 37580558 47199955) (.lf 42569128 53518810)) (.spT (.lf 37594003 47169898) (.lf 42631516 53498014))) (.spC (.spT (.lf 37625831 47115846) (.lf 42714913 53456341)) (.spT (.lf 37680974 47085686) (.lf 42777514 53435474)))) (.spC (.spC (.spT (.lf 37754499 47052531) (.lf 42860983 53414708)) (.spT (.lf 37809830 47022269) (.lf 42923798 53393770))) (.spC (.spT (.lf 37799795 46988815) (.lf 43007767 53372780)) (.spT (.lf 37939316 46958449) (.lf 43070798 53351770)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37927950 46924519) (.lf 43153579 53330129)) (.spT (.lf 38002100 46890905) (.lf 43237945 53309037))) (.spC (.spT (.lf 38057840 46860316) (.lf 43301365 53287863)) (.spT (.lf 38132245 46847750) (.lf 43386021 53287863)))) (.spC (.spC (.spT (.lf 38206695 46814023) (.lf 43470729 53266709)) (.spT (.lf 38281391 46801408) (.lf 43555716 53266709))) (.spC (.spT (.lf 38356232 46788726) (.lf 43640869 53266668)) (.spT (.lf 38431220 46754732) (.lf 43726188 53245338))))) (.spC (.spC (.spC (.spT (.lf 38506365 46741748) (.lf 43811686 53245046)) (.spT (.lf 38581646 46729034) (.lf 43897340 53245046))) (.spC (.spT (.lf 38657075 46716295) (.lf 43983161 53245046)) (.spT (.lf 38732651 46703531) (.lf 44069149 53245046)))) (.spC (.spC (.spT (.lf 38827251 46860120) (.lf 44176784 53245046)) (.spT (.lf 38903160 46847637) (.lf 44263151 53245046))) (.spC (.spT (.lf 38979217 46835130) (.lf 44349687 53245046)) (.spT (.lf 39055423 46822598) (.lf 44436392 53245046))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B10_sub_83_p0 c4_B10_sub_83_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B10_sub_83_p2 c4_B10_sub_83_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B10_sub_83_p4 c4_B10_sub_83_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B10_sub_83_p6 c4_B10_sub_83_p7)))

private theorem c4_B10_sub_84_p0 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61873489 79051459) (.lf 71349609 91314673)) (.spT (.lf 62115655 78968555) (.lf 71628864 91279766))) (.spC (.spT (.lf 62388894 78914399) (.lf 71943949 91279766)) (.spT (.lf 62411866 78606682) (.lf 72296098 91314981)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_84_p1 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 62686343 78834393) (.lf 72614044 91314932)) (.spT (.lf 62993178 78808846) (.lf 72969473 91350475))) (.spC (.spT (.lf 63300961 78783059) (.lf 73326000 91385965)) (.spT (.lf 63610955 78793158) (.lf 73685089 91457783)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_84_p2 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 63778299 78800358) (.lf 74046461 91527093)) (.spT (.lf 64090326 78774320) (.lf 74408724 91563320))) (.spC (.spT (.lf 64403701 78930209) (.lf 74772550 91635701)) (.spT (.lf 64750635 78971618) (.lf 75175341 91745553)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_84_p3 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64950675 79012826) (.lf 75578967 91855346)) (.spT (.lf 65268749 79172296) (.lf 75949090 91929370))) (.spC (.spT (.lf 65651811 79245765) (.lf 76394834 92077710)) (.spT (.lf 65973318 79295160) (.lf 76768952 92189945)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_84 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 61873489 79051459) (.lf 71349609 91314673)) (.spT (.lf 62115655 78968555) (.lf 71628864 91279766))) (.spC (.spT (.lf 62388894 78914399) (.lf 71943949 91279766)) (.spT (.lf 62411866 78606682) (.lf 72296098 91314981)))) (.spC (.spC (.spT (.lf 62686343 78834393) (.lf 72614044 91314932)) (.spT (.lf 62993178 78808846) (.lf 72969473 91350475))) (.spC (.spT (.lf 63300961 78783059) (.lf 73326000 91385965)) (.spT (.lf 63610955 78793158) (.lf 73685089 91457783))))) (.spC (.spC (.spC (.spT (.lf 63778299 78800358) (.lf 74046461 91527093)) (.spT (.lf 64090326 78774320) (.lf 74408724 91563320))) (.spC (.spT (.lf 64403701 78930209) (.lf 74772550 91635701)) (.spT (.lf 64750635 78971618) (.lf 75175341 91745553)))) (.spC (.spC (.spT (.lf 64950675 79012826) (.lf 75578967 91855346)) (.spT (.lf 65268749 79172296) (.lf 75949090 91929370))) (.spC (.spT (.lf 65651811 79245765) (.lf 76394834 92077710)) (.spT (.lf 65973318 79295160) (.lf 76768952 92189945)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B10_sub_84_p0 c4_B10_sub_84_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B10_sub_84_p2 c4_B10_sub_84_p3))

private theorem c4_B10_sub_85_p0 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 110550920 141375111) (.lf 129821264 166223712)) (.spT (.lf 111745478 141489187) (.lf 131224048 166606290))) (.spC (.spT (.lf 112546510 141579928) (.lf 132773763 166993656)) (.spT (.lf 114023561 141958606) (.lf 134207042 167384550)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_85_p1 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 115095717 142446505) (.lf 135781122 167905466)) (.spT (.lf 116452444 142679921) (.lf 137381686 168438987))) (.spC (.spT (.lf 118208500 143295774) (.lf 139132763 169111424)) (.spT (.lf 119444306 143925033) (.lf 140911255 169795459)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_85 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 110550920 141375111) (.lf 129821264 166223712)) (.spT (.lf 111745478 141489187) (.lf 131224048 166606290))) (.spC (.spT (.lf 112546510 141579928) (.lf 132773763 166993656)) (.spT (.lf 114023561 141958606) (.lf 134207042 167384550)))) (.spC (.spC (.spT (.lf 115095717 142446505) (.lf 135781122 167905466)) (.spT (.lf 116452444 142679921) (.lf 137381686 168438987))) (.spC (.spT (.lf 118208500 143295774) (.lf 139132763 169111424)) (.spT (.lf 119444306 143925033) (.lf 140911255 169795459))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B10_sub_85_p0 c4_B10_sub_85_p1)

theorem c4_B10_sub_86 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 208338767 266460657) (.lf 246920020 316134020)) (.spT (.lf 213485475 267923656) (.lf 253019823 318329949))) (.spC (.spT (.lf 218958194 270135660) (.lf 259506007 320820427)) (.spT (.lf 224594741 272696997) (.lf 266186360 323646730)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_87 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 403410746 515895334) (.lf 403410746 515895334)) (.lf 555393399 714786213)) (.spT (.spC (.lf 427216436 525058888) (.lf 427216436 525058888)) (.lf 585444745 724822129))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_88 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 702757856 909158813) (.lf 775456945 1004576366)) (.lf 797256939 1013919221)) (.lf 1082649146 1389532190)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_89 :
    evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1356994852 1759839621) (.lf 1612156278 2113586142)) (.spT (.lf 1969265761 2603943061) (.lf 2080806204 2761638171))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_bot_s2_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B10_sub_91_p0 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15904437 19112750) (.lf 18676770 22322819)) (.spT (.lf 15888935 19079471) (.lf 18658566 22286412))) (.lf 29560980 35393653)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_91_p1 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15881151 19045498) (.lf 18649425 22250868)) (.spT (.lf 15922901 18997216) (.lf 18613071 22196338))) (.lf 29517698 35090134)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_91_p2 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15850103 18958521) (.lf 18612964 22157624)) (.spT (.lf 15850103 18922238) (.lf 18612964 22121341))) (.lf 29459990 34971789)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_91_p3 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15826907 18882176) (.lf 18585726 22076598)) (.spT (.lf 15819194 18856561) (.lf 18576669 22049426))) (.lf 29416878 34857006)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_91_p4 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15803847 18820743) (.lf 18558646 22010511)) (.spT (.lf 15788444 18787675) (.lf 18540558 21974334))) (.lf 29374018 34754209)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_91_p5 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15780720 18741745) (.lf 18531487 21926845)) (.spT (.lf 15765339 18717757) (.lf 18513426 21899752))) (.lf 29331031 34639762)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_91_p6 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15757592 18677707) (.lf 18504328 21858138)) (.spT (.lf 15742234 18644736) (.lf 18486293 21822068))) (.lf 29288045 34525371)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_91_p7 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15734532 18607438) (.lf 18477249 21783215)) (.spT (.lf 15719196 18565511) (.lf 18459240 21738193))) (.lf 29245184 34422906)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_91_p8 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15711695 18531484) (.lf 18450431 21702651)) (.spT (.lf 15696382 18498609) (.lf 18432448 21666686))) (.lf 29202738 34332988)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_91_p9 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15688703 18467762) (.lf 18423430 21634289)) (.spT (.lf 15673411 18434935) (.lf 18405474 21598376))) (.lf 29160002 34219208)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_91_p10 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15665710 18404007) (.lf 18396430 21565894)) (.spT (.lf 15658075 18360722) (.lf 18387465 21521068))) (.lf 29117267 34105473)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_91_p11 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15650426 18332114) (.lf 18378482 21490916)) (.spT (.lf 15635172 18299367) (.lf 18360569 21455090))) (.lf 29088859 34018261)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_91_p12 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15627575 18265442) (.lf 18351648 21419632)) (.spT (.lf 15612344 18223800) (.lf 18333761 21374915))) (.lf 29046387 33824167)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_91_p13 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15604694 18198246) (.lf 18324779 21347817)) (.spT (.lf 15597090 18164060) (.lf 18315848 21312096))) (.lf 29003859 33734191)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_91_p14 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15589459 18132840) (.lf 18306888 21279336)) (.spT (.lf 15574265 18109142) (.lf 18289045 21252572))) (.lf 28975542 33635774)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_91_p15 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15566634 18074690) (.lf 18280084 21216580)) (.spT (.lf 15559048 18040588) (.lf 18271176 21180946))) (.lf 28933118 33453873)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_91 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15904437 19112750) (.lf 18676770 22322819)) (.spT (.lf 15888935 19079471) (.lf 18658566 22286412))) (.lf 29560980 35393653)) (.spT (.spC (.spT (.lf 15881151 19045498) (.lf 18649425 22250868)) (.spT (.lf 15922901 18997216) (.lf 18613071 22196338))) (.lf 29517698 35090134))) (.spC (.spT (.spC (.spT (.lf 15850103 18958521) (.lf 18612964 22157624)) (.spT (.lf 15850103 18922238) (.lf 18612964 22121341))) (.lf 29459990 34971789)) (.spT (.spC (.spT (.lf 15826907 18882176) (.lf 18585726 22076598)) (.spT (.lf 15819194 18856561) (.lf 18576669 22049426))) (.lf 29416878 34857006)))) (.spC (.spC (.spT (.spC (.spT (.lf 15803847 18820743) (.lf 18558646 22010511)) (.spT (.lf 15788444 18787675) (.lf 18540558 21974334))) (.lf 29374018 34754209)) (.spT (.spC (.spT (.lf 15780720 18741745) (.lf 18531487 21926845)) (.spT (.lf 15765339 18717757) (.lf 18513426 21899752))) (.lf 29331031 34639762))) (.spC (.spT (.spC (.spT (.lf 15757592 18677707) (.lf 18504328 21858138)) (.spT (.lf 15742234 18644736) (.lf 18486293 21822068))) (.lf 29288045 34525371)) (.spT (.spC (.spT (.lf 15734532 18607438) (.lf 18477249 21783215)) (.spT (.lf 15719196 18565511) (.lf 18459240 21738193))) (.lf 29245184 34422906))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15711695 18531484) (.lf 18450431 21702651)) (.spT (.lf 15696382 18498609) (.lf 18432448 21666686))) (.lf 29202738 34332988)) (.spT (.spC (.spT (.lf 15688703 18467762) (.lf 18423430 21634289)) (.spT (.lf 15673411 18434935) (.lf 18405474 21598376))) (.lf 29160002 34219208))) (.spC (.spT (.spC (.spT (.lf 15665710 18404007) (.lf 18396430 21565894)) (.spT (.lf 15658075 18360722) (.lf 18387465 21521068))) (.lf 29117267 34105473)) (.spT (.spC (.spT (.lf 15650426 18332114) (.lf 18378482 21490916)) (.spT (.lf 15635172 18299367) (.lf 18360569 21455090))) (.lf 29088859 34018261)))) (.spC (.spC (.spT (.spC (.spT (.lf 15627575 18265442) (.lf 18351648 21419632)) (.spT (.lf 15612344 18223800) (.lf 18333761 21374915))) (.lf 29046387 33824167)) (.spT (.spC (.spT (.lf 15604694 18198246) (.lf 18324779 21347817)) (.spT (.lf 15597090 18164060) (.lf 18315848 21312096))) (.lf 29003859 33734191))) (.spC (.spT (.spC (.spT (.lf 15589459 18132840) (.lf 18306888 21279336)) (.spT (.lf 15574265 18109142) (.lf 18289045 21252572))) (.lf 28975542 33635774)) (.spT (.spC (.spT (.lf 15566634 18074690) (.lf 18280084 21216580)) (.spT (.lf 15559048 18040588) (.lf 18271176 21180946))) (.lf 28933118 33453873)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩) (by decide +kernel) c4_B10_sub_91_p0 c4_B10_sub_91_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩) (by decide +kernel) c4_B10_sub_91_p2 c4_B10_sub_91_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩) (by decide +kernel) c4_B10_sub_91_p4 c4_B10_sub_91_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩) (by decide +kernel) c4_B10_sub_91_p6 c4_B10_sub_91_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩) (by decide +kernel) c4_B10_sub_91_p8 c4_B10_sub_91_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩) (by decide +kernel) c4_B10_sub_91_p10 c4_B10_sub_91_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩) (by decide +kernel) c4_B10_sub_91_p12 c4_B10_sub_91_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩) (by decide +kernel) c4_B10_sub_91_p14 c4_B10_sub_91_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 37225184 47583164) (.lf 42073497 53828448)) (.spT (.lf 37197444 47532903) (.lf 42135158 53787341))) (.spC (.spT (.lf 37316110 47485694) (.lf 42176265 53746233)) (.spT (.lf 37288329 47435286) (.lf 42238107 53705005)))) (.spC (.spC (.spT (.lf 37342854 47384850) (.lf 42299870 53663737)) (.spT (.lf 37397608 47334294) (.lf 42361893 53622388))) (.spC (.spT (.lf 37452471 47283620) (.lf 42424037 53580938)) (.spT (.lf 37525691 47250573) (.lf 42506978 53560203))))) (.spC (.spC (.spC (.spT (.lf 37580558 47199955) (.lf 42569128 53518810)) (.spT (.lf 37594003 47169898) (.lf 42631516 53498014))) (.spC (.spT (.lf 37625831 47115846) (.lf 42714913 53456341)) (.spT (.lf 37680974 47085686) (.lf 42777514 53435474)))) (.spC (.spC (.spT (.lf 37754499 47052531) (.lf 42860983 53414708)) (.spT (.lf 37809830 47022269) (.lf 42923798 53393770))) (.spC (.spT (.lf 37799795 46988815) (.lf 43007767 53372780)) (.spT (.lf 37939316 46958449) (.lf 43070798 53351770)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37927950 46924519) (.lf 43153579 53330129)) (.spT (.lf 38002100 46890905) (.lf 43237945 53309037))) (.spC (.spT (.lf 38057840 46860316) (.lf 43301365 53287863)) (.spT (.lf 38132245 46847750) (.lf 43386021 53287863)))) (.spC (.spC (.spT (.lf 38206695 46814023) (.lf 43470729 53266709)) (.spT (.lf 38281391 46801408) (.lf 43555716 53266709))) (.spC (.spT (.lf 38356232 46788726) (.lf 43640869 53266668)) (.spT (.lf 38431220 46754732) (.lf 43726188 53245338))))) (.spC (.spC (.spC (.spT (.lf 38506365 46741748) (.lf 43811686 53245046)) (.spT (.lf 38581646 46729034) (.lf 43897340 53245046))) (.spC (.spT (.lf 38657075 46716295) (.lf 43983161 53245046)) (.spT (.lf 38732651 46703531) (.lf 44069149 53245046)))) (.spC (.spC (.spT (.lf 38827251 46860120) (.lf 44176784 53245046)) (.spT (.lf 38903160 46847637) (.lf 44263151 53245046))) (.spC (.spT (.lf 38979217 46835130) (.lf 44349687 53245046)) (.spT (.lf 39055423 46822598) (.lf 44436392 53245046))))))) = true) ∧
    (evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 61873489 79051459) (.lf 71349609 91314673)) (.spT (.lf 62115655 78968555) (.lf 71628864 91279766))) (.spC (.spT (.lf 62388894 78914399) (.lf 71943949 91279766)) (.spT (.lf 62411866 78606682) (.lf 72296098 91314981)))) (.spC (.spC (.spT (.lf 62686343 78834393) (.lf 72614044 91314932)) (.spT (.lf 62993178 78808846) (.lf 72969473 91350475))) (.spC (.spT (.lf 63300961 78783059) (.lf 73326000 91385965)) (.spT (.lf 63610955 78793158) (.lf 73685089 91457783))))) (.spC (.spC (.spC (.spT (.lf 63778299 78800358) (.lf 74046461 91527093)) (.spT (.lf 64090326 78774320) (.lf 74408724 91563320))) (.spC (.spT (.lf 64403701 78930209) (.lf 74772550 91635701)) (.spT (.lf 64750635 78971618) (.lf 75175341 91745553)))) (.spC (.spC (.spT (.lf 64950675 79012826) (.lf 75578967 91855346)) (.spT (.lf 65268749 79172296) (.lf 75949090 91929370))) (.spC (.spT (.lf 65651811 79245765) (.lf 76394834 92077710)) (.spT (.lf 65973318 79295160) (.lf 76768952 92189945)))))) = true) ∧
    (evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 110550920 141375111) (.lf 129821264 166223712)) (.spT (.lf 111745478 141489187) (.lf 131224048 166606290))) (.spC (.spT (.lf 112546510 141579928) (.lf 132773763 166993656)) (.spT (.lf 114023561 141958606) (.lf 134207042 167384550)))) (.spC (.spC (.spT (.lf 115095717 142446505) (.lf 135781122 167905466)) (.spT (.lf 116452444 142679921) (.lf 137381686 168438987))) (.spC (.spT (.lf 118208500 143295774) (.lf 139132763 169111424)) (.spT (.lf 119444306 143925033) (.lf 140911255 169795459))))) = true) ∧
    (evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 208338767 266460657) (.lf 246920020 316134020)) (.spT (.lf 213485475 267923656) (.lf 253019823 318329949))) (.spC (.spT (.lf 218958194 270135660) (.lf 259506007 320820427)) (.spT (.lf 224594741 272696997) (.lf 266186360 323646730)))) = true) ∧
    (evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 403410746 515895334) (.lf 403410746 515895334)) (.lf 555393399 714786213)) (.spT (.spC (.lf 427216436 525058888) (.lf 427216436 525058888)) (.lf 585444745 724822129))) = true) ∧
    (evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 702757856 909158813) (.lf 775456945 1004576366)) (.lf 797256939 1013919221)) (.lf 1082649146 1389532190)) = true) ∧
    (evalC4Tree fn4_B10_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1356994852 1759839621) (.lf 1612156278 2113586142)) (.spT (.lf 1969265761 2603943061) (.lf 2080806204 2761638171))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true) ∧
    (evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15904437 19112750) (.lf 18676770 22322819)) (.spT (.lf 15888935 19079471) (.lf 18658566 22286412))) (.lf 29560980 35393653)) (.spT (.spC (.spT (.lf 15881151 19045498) (.lf 18649425 22250868)) (.spT (.lf 15922901 18997216) (.lf 18613071 22196338))) (.lf 29517698 35090134))) (.spC (.spT (.spC (.spT (.lf 15850103 18958521) (.lf 18612964 22157624)) (.spT (.lf 15850103 18922238) (.lf 18612964 22121341))) (.lf 29459990 34971789)) (.spT (.spC (.spT (.lf 15826907 18882176) (.lf 18585726 22076598)) (.spT (.lf 15819194 18856561) (.lf 18576669 22049426))) (.lf 29416878 34857006)))) (.spC (.spC (.spT (.spC (.spT (.lf 15803847 18820743) (.lf 18558646 22010511)) (.spT (.lf 15788444 18787675) (.lf 18540558 21974334))) (.lf 29374018 34754209)) (.spT (.spC (.spT (.lf 15780720 18741745) (.lf 18531487 21926845)) (.spT (.lf 15765339 18717757) (.lf 18513426 21899752))) (.lf 29331031 34639762))) (.spC (.spT (.spC (.spT (.lf 15757592 18677707) (.lf 18504328 21858138)) (.spT (.lf 15742234 18644736) (.lf 18486293 21822068))) (.lf 29288045 34525371)) (.spT (.spC (.spT (.lf 15734532 18607438) (.lf 18477249 21783215)) (.spT (.lf 15719196 18565511) (.lf 18459240 21738193))) (.lf 29245184 34422906))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15711695 18531484) (.lf 18450431 21702651)) (.spT (.lf 15696382 18498609) (.lf 18432448 21666686))) (.lf 29202738 34332988)) (.spT (.spC (.spT (.lf 15688703 18467762) (.lf 18423430 21634289)) (.spT (.lf 15673411 18434935) (.lf 18405474 21598376))) (.lf 29160002 34219208))) (.spC (.spT (.spC (.spT (.lf 15665710 18404007) (.lf 18396430 21565894)) (.spT (.lf 15658075 18360722) (.lf 18387465 21521068))) (.lf 29117267 34105473)) (.spT (.spC (.spT (.lf 15650426 18332114) (.lf 18378482 21490916)) (.spT (.lf 15635172 18299367) (.lf 18360569 21455090))) (.lf 29088859 34018261)))) (.spC (.spC (.spT (.spC (.spT (.lf 15627575 18265442) (.lf 18351648 21419632)) (.spT (.lf 15612344 18223800) (.lf 18333761 21374915))) (.lf 29046387 33824167)) (.spT (.spC (.spT (.lf 15604694 18198246) (.lf 18324779 21347817)) (.spT (.lf 15597090 18164060) (.lf 18315848 21312096))) (.lf 29003859 33734191))) (.spC (.spT (.spC (.spT (.lf 15589459 18132840) (.lf 18306888 21279336)) (.spT (.lf 15574265 18109142) (.lf 18289045 21252572))) (.lf 28975542 33635774)) (.spT (.spC (.spT (.lf 15566634 18074690) (.lf 18280084 21216580)) (.spT (.lf 15559048 18040588) (.lf 18271176 21180946))) (.lf 28933118 33453873)))))) = true) :=
  ⟨c4_B10_sub_83, c4_B10_sub_84, c4_B10_sub_85, c4_B10_sub_86, c4_B10_sub_87, c4_B10_sub_88, c4_B10_sub_89, c4_B10_bot_s2_0, c4_B10_sub_91⟩
