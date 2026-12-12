-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P08_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:42:39.735832+00:00
-- url     : https://prove2.me/submissions/0cfb7081-6600-4aa0-ae3e-36f6e9b4ef14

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

private theorem c4_B1b_sub_150_p0 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16285138 16794831) (.lf 22299625 22299625)) (.spT (.lf 16269266 16778959) (.lf 22276012 22276012))) (.spC (.spT (.lf 27966999 27966999) (.lf 30253796 31071318)) (.spT (.lf 27937385 27937385) (.lf 30224237 31041759)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_150_p1 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16253363 16763353) (.lf 22252605 22252605)) (.spT (.lf 16237521 16747511) (.lf 22229403 22229403))) (.spC (.spT (.lf 27908029 27908029) (.lf 30180013 30997232)) (.spT (.lf 27878930 27878930) (.lf 30165262 30967731)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_150_p2 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16221649 16719898) (.lf 22206404 22206404)) (.spT (.lf 16205838 16704087) (.lf 22183607 22183607))) (.spC (.spT (.lf 27850086 27850086) (.lf 30121125 30926004)) (.spT (.lf 27821495 27821495) (.lf 30106403 30896560)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_150_p3 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16189997 16676551) (.lf 22161011 22161011)) (.spT (.lf 16174217 16660771) (.lf 22138615 22138615))) (.spC (.spT (.lf 27793157 27793157) (.lf 30062352 30854937)) (.spT (.lf 27765069 27765069) (.lf 30047659 30825551)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_150_p4 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16240484 16663090) (.lf 22116417 22116417)) (.spT (.lf 16150570 16628830) (.lf 22094417 22094417))) (.spC (.spT (.lf 27737230 27737230) (.lf 30018401 30801590)) (.spT (.lf 27709638 27709638) (.lf 30003729 30772246)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_150_p5 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16134783 16607245) (.lf 22072613 22072613)) (.spT (.lf 16119057 16582285) (.lf 22051003 22051003))) (.spC (.spT (.lf 27682292 27682292) (.lf 29959828 30728044)) (.spT (.lf 27655191 27655191) (.lf 29945185 30698758)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_150_p6 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16103319 16573329) (.lf 22029587 22029587)) (.spT (.lf 16087624 16557634) (.lf 22008364 22008364))) (.spC (.spT (.lf 27628332 27628332) (.lf 29901406 30657377)) (.spT (.lf 27601715 27601715) (.lf 29886791 30628148)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_150_p7 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16079742 16538036) (.lf 21987332 21987332)) (.spT (.lf 16064070 16522364) (.lf 21966491 21966491))) (.spC (.spT (.lf 27575338 27575338) (.lf 29857626 30601463)) (.spT (.lf 27549200 27549200) (.lf 29843033 30572277)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_150 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16285138 16794831) (.lf 22299625 22299625)) (.spT (.lf 16269266 16778959) (.lf 22276012 22276012))) (.spC (.spT (.lf 27966999 27966999) (.lf 30253796 31071318)) (.spT (.lf 27937385 27937385) (.lf 30224237 31041759)))) (.spT (.spC (.spT (.lf 16253363 16763353) (.lf 22252605 22252605)) (.spT (.lf 16237521 16747511) (.lf 22229403 22229403))) (.spC (.spT (.lf 27908029 27908029) (.lf 30180013 30997232)) (.spT (.lf 27878930 27878930) (.lf 30165262 30967731))))) (.spC (.spT (.spC (.spT (.lf 16221649 16719898) (.lf 22206404 22206404)) (.spT (.lf 16205838 16704087) (.lf 22183607 22183607))) (.spC (.spT (.lf 27850086 27850086) (.lf 30121125 30926004)) (.spT (.lf 27821495 27821495) (.lf 30106403 30896560)))) (.spT (.spC (.spT (.lf 16189997 16676551) (.lf 22161011 22161011)) (.spT (.lf 16174217 16660771) (.lf 22138615 22138615))) (.spC (.spT (.lf 27793157 27793157) (.lf 30062352 30854937)) (.spT (.lf 27765069 27765069) (.lf 30047659 30825551)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16240484 16663090) (.lf 22116417 22116417)) (.spT (.lf 16150570 16628830) (.lf 22094417 22094417))) (.spC (.spT (.lf 27737230 27737230) (.lf 30018401 30801590)) (.spT (.lf 27709638 27709638) (.lf 30003729 30772246)))) (.spT (.spC (.spT (.lf 16134783 16607245) (.lf 22072613 22072613)) (.spT (.lf 16119057 16582285) (.lf 22051003 22051003))) (.spC (.spT (.lf 27682292 27682292) (.lf 29959828 30728044)) (.spT (.lf 27655191 27655191) (.lf 29945185 30698758))))) (.spC (.spT (.spC (.spT (.lf 16103319 16573329) (.lf 22029587 22029587)) (.spT (.lf 16087624 16557634) (.lf 22008364 22008364))) (.spC (.spT (.lf 27628332 27628332) (.lf 29901406 30657377)) (.spT (.lf 27601715 27601715) (.lf 29886791 30628148)))) (.spT (.spC (.spT (.lf 16079742 16538036) (.lf 21987332 21987332)) (.spT (.lf 16064070 16522364) (.lf 21966491 21966491))) (.spC (.spT (.lf 27575338 27575338) (.lf 29857626 30601463)) (.spT (.lf 27549200 27549200) (.lf 29843033 30572277))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩) (by decide +kernel) c4_B1b_sub_150_p0 c4_B1b_sub_150_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩) (by decide +kernel) c4_B1b_sub_150_p2 c4_B1b_sub_150_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩) (by decide +kernel) c4_B1b_sub_150_p4 c4_B1b_sub_150_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩) (by decide +kernel) c4_B1b_sub_150_p6 c4_B1b_sub_150_p7)))

private theorem c4_B1b_sub_151_p0 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16048130 16497278) (.lf 21945839 21945839)) (.spT (.lf 16040310 16480273) (.lf 21925374 21925374))) (.spC (.spT (.lf 27523299 27523299) (.lf 29813493 30535284)) (.spT (.lf 27497634 27497634) (.lf 29798928 30520719)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_151_p1 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16032474 16482408) (.lf 21905097 21905097)) (.spT (.lf 16009034 16449793) (.lf 21885006 21885006))) (.spC (.spT (.lf 27472203 27472203) (.lf 29769856 30474744)) (.spT (.lf 27447006 27447006) (.lf 29740756 30445644)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_151_p2 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16001149 16436205) (.lf 21865099 21865099)) (.spT (.lf 15977767 16412823) (.lf 21845377 21845377))) (.spC (.spT (.lf 27422040 27422040) (.lf 29711733 30409349)) (.spT (.lf 27397305 27397305) (.lf 29697218 30394835)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_151_p3 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15969938 16402498) (.lf 21825837 21825837)) (.spT (.lf 15962156 16385576) (.lf 21806479 21806479))) (.spC (.spT (.lf 27372800 27372800) (.lf 29682725 30368321)) (.spT (.lf 27348522 27348522) (.lf 29653738 30339334)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_151_p4 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15946628 16373599) (.lf 21787302 21787302)) (.spT (.lf 15931086 16358056) (.lf 21768305 21768305))) (.spC (.spT (.lf 27324471 27324471) (.lf 29624927 30305486)) (.spT (.lf 27300645 27300645) (.lf 29595982 30262069)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_151_p5 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15923292 16338644) (.lf 21749486 21749486)) (.spT (.lf 15907772 16323124) (.lf 21730845 21730845))) (.spC (.spT (.lf 27277044 27277044) (.lf 29567122 30235692)) (.spT (.lf 27253666 27253666) (.lf 29552671 30206790)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_151_p6 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15899993 16303761) (.lf 21712382 21712382)) (.spT (.lf 15884496 16288264) (.lf 21694094 21694094))) (.spC (.spT (.lf 27230510 27230510) (.lf 29538290 30180476)) (.spT (.lf 27207574 27207574) (.lf 29495000 30151616)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_151_p7 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15876687 16274718) (.lf 21675981 21675981)) (.spT (.lf 15861220 16259251) (.lf 21658042 21658042))) (.spC (.spT (.lf 27184858 27184858) (.lf 29466224 30115692)) (.spT (.lf 27162360 27162360) (.lf 29466224 30086888)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_151 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16048130 16497278) (.lf 21945839 21945839)) (.spT (.lf 16040310 16480273) (.lf 21925374 21925374))) (.spC (.spT (.lf 27523299 27523299) (.lf 29813493 30535284)) (.spT (.lf 27497634 27497634) (.lf 29798928 30520719)))) (.spT (.spC (.spT (.lf 16032474 16482408) (.lf 21905097 21905097)) (.spT (.lf 16009034 16449793) (.lf 21885006 21885006))) (.spC (.spT (.lf 27472203 27472203) (.lf 29769856 30474744)) (.spT (.lf 27447006 27447006) (.lf 29740756 30445644))))) (.spC (.spT (.spC (.spT (.lf 16001149 16436205) (.lf 21865099 21865099)) (.spT (.lf 15977767 16412823) (.lf 21845377 21845377))) (.spC (.spT (.lf 27422040 27422040) (.lf 29711733 30409349)) (.spT (.lf 27397305 27397305) (.lf 29697218 30394835)))) (.spT (.spC (.spT (.lf 15969938 16402498) (.lf 21825837 21825837)) (.spT (.lf 15962156 16385576) (.lf 21806479 21806479))) (.spC (.spT (.lf 27372800 27372800) (.lf 29682725 30368321)) (.spT (.lf 27348522 27348522) (.lf 29653738 30339334)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15946628 16373599) (.lf 21787302 21787302)) (.spT (.lf 15931086 16358056) (.lf 21768305 21768305))) (.spC (.spT (.lf 27324471 27324471) (.lf 29624927 30305486)) (.spT (.lf 27300645 27300645) (.lf 29595982 30262069)))) (.spT (.spC (.spT (.lf 15923292 16338644) (.lf 21749486 21749486)) (.spT (.lf 15907772 16323124) (.lf 21730845 21730845))) (.spC (.spT (.lf 27277044 27277044) (.lf 29567122 30235692)) (.spT (.lf 27253666 27253666) (.lf 29552671 30206790))))) (.spC (.spT (.spC (.spT (.lf 15899993 16303761) (.lf 21712382 21712382)) (.spT (.lf 15884496 16288264) (.lf 21694094 21694094))) (.spC (.spT (.lf 27230510 27230510) (.lf 29538290 30180476)) (.spT (.lf 27207574 27207574) (.lf 29495000 30151616)))) (.spT (.spC (.spT (.lf 15876687 16274718) (.lf 21675981 21675981)) (.spT (.lf 15861220 16259251) (.lf 21658042 21658042))) (.spC (.spT (.lf 27184858 27184858) (.lf 29466224 30115692)) (.spT (.lf 27162360 27162360) (.lf 29466224 30086888))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩) (by decide +kernel) c4_B1b_sub_151_p0 c4_B1b_sub_151_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩) (by decide +kernel) c4_B1b_sub_151_p2 c4_B1b_sub_151_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩) (by decide +kernel) c4_B1b_sub_151_p4 c4_B1b_sub_151_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩) (by decide +kernel) c4_B1b_sub_151_p6 c4_B1b_sub_151_p7)))

private theorem c4_B1b_sub_152_p0 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43755920 43755920) (.lf 48587031 50243043)) (.spT (.lf 43639726 43639726) (.lf 48468583 50077217))) (.spC (.spT (.lf 43525459 43525459) (.lf 48350413 49959047)) (.spT (.lf 43413088 43413088) (.lf 48232428 49817465)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_152_p1 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43302587 43302587) (.lf 48114326 49675810)) (.spT (.lf 43193928 43193928) (.lf 47996916 49534919))) (.spC (.spT (.lf 43087085 43087085) (.lf 47903446 49441289)) (.spT (.lf 42982030 42982030) (.lf 47786608 49277716)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_152_p2 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42878740 42878740) (.lf 47671973 49163099)) (.spT (.lf 42777189 42777189) (.lf 47578955 49023571))) (.spC (.spT (.lf 42677352 42677352) (.lf 47462681 48884089)) (.spT (.lf 42579208 42579208) (.lf 47370071 48791478)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_152_p3 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42482732 42482732) (.lf 47278225 48676501)) (.spT (.lf 42387903 42387903) (.lf 47185975 48561189))) (.spC (.spT (.lf 42294698 42294698) (.lf 47070965 48446089)) (.spT (.lf 42203096 42203096) (.lf 47002081 48331282)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_152_p4 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42113077 42113077) (.lf 46912074 48218649)) (.spT (.lf 42024620 42024620) (.lf 46820583 48104285))) (.spC (.spT (.lf 41937706 41937706) (.lf 46729248 47990166)) (.spT (.lf 41852315 41852315) (.lf 46638069 47876192)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_152_p5 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41768429 41768429) (.lf 46546911 47784990)) (.spT (.lf 41686029 41686029) (.lf 46478794 47671461))) (.spC (.spT (.lf 41605098 41605098) (.lf 46388048 47558076)) (.spT (.lf 41525618 41525618) (.lf 46297534 47467562)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_152_p6 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41447572 41447572) (.lf 46229463 47376993)) (.spT (.lf 41370943 41370943) (.lf 46161810 47286789))) (.spC (.spT (.lf 41295716 41295716) (.lf 46071738 47196717)) (.spT (.lf 41221874 41221874) (.lf 46004283 47084292)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_152_p7 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41149403 41149403) (.lf 45937058 46994779)) (.spT (.lf 41078286 41078286) (.lf 45847424 46905145))) (.spC (.spT (.lf 41008511 41008511) (.lf 45780396 46815730)) (.spT (.lf 40940062 40940062) (.lf 45713367 46726359)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_152 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43755920 43755920) (.lf 48587031 50243043)) (.spT (.lf 43639726 43639726) (.lf 48468583 50077217))) (.spC (.spT (.lf 43525459 43525459) (.lf 48350413 49959047)) (.spT (.lf 43413088 43413088) (.lf 48232428 49817465)))) (.spC (.spC (.spT (.lf 43302587 43302587) (.lf 48114326 49675810)) (.spT (.lf 43193928 43193928) (.lf 47996916 49534919))) (.spC (.spT (.lf 43087085 43087085) (.lf 47903446 49441289)) (.spT (.lf 42982030 42982030) (.lf 47786608 49277716))))) (.spC (.spC (.spC (.spT (.lf 42878740 42878740) (.lf 47671973 49163099)) (.spT (.lf 42777189 42777189) (.lf 47578955 49023571))) (.spC (.spT (.lf 42677352 42677352) (.lf 47462681 48884089)) (.spT (.lf 42579208 42579208) (.lf 47370071 48791478)))) (.spC (.spC (.spT (.lf 42482732 42482732) (.lf 47278225 48676501)) (.spT (.lf 42387903 42387903) (.lf 47185975 48561189))) (.spC (.spT (.lf 42294698 42294698) (.lf 47070965 48446089)) (.spT (.lf 42203096 42203096) (.lf 47002081 48331282)))))) (.spC (.spC (.spC (.spC (.spT (.lf 42113077 42113077) (.lf 46912074 48218649)) (.spT (.lf 42024620 42024620) (.lf 46820583 48104285))) (.spC (.spT (.lf 41937706 41937706) (.lf 46729248 47990166)) (.spT (.lf 41852315 41852315) (.lf 46638069 47876192)))) (.spC (.spC (.spT (.lf 41768429 41768429) (.lf 46546911 47784990)) (.spT (.lf 41686029 41686029) (.lf 46478794 47671461))) (.spC (.spT (.lf 41605098 41605098) (.lf 46388048 47558076)) (.spT (.lf 41525618 41525618) (.lf 46297534 47467562))))) (.spC (.spC (.spC (.spT (.lf 41447572 41447572) (.lf 46229463 47376993)) (.spT (.lf 41370943 41370943) (.lf 46161810 47286789))) (.spC (.spT (.lf 41295716 41295716) (.lf 46071738 47196717)) (.spT (.lf 41221874 41221874) (.lf 46004283 47084292)))) (.spC (.spC (.spT (.lf 41149403 41149403) (.lf 45937058 46994779)) (.spT (.lf 41078286 41078286) (.lf 45847424 46905145))) (.spC (.spT (.lf 41008511 41008511) (.lf 45780396 46815730)) (.spT (.lf 40940062 40940062) (.lf 45713367 46726359))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B1b_sub_152_p0 c4_B1b_sub_152_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B1b_sub_152_p2 c4_B1b_sub_152_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B1b_sub_152_p4 c4_B1b_sub_152_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B1b_sub_152_p6 c4_B1b_sub_152_p7)))

private theorem c4_B1b_sub_153_p0 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 73085023 73085023) (.lf 96594978 96594978)) (.spT (.lf 72702782 72702782) (.lf 96089777 96089777))) (.spC (.spT (.lf 72333141 72333141) (.lf 95601230 95601230)) (.spT (.lf 71975734 71975734) (.lf 95128852 95128852)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_153_p1 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 71630213 71630213) (.lf 94672184 94672184)) (.spT (.lf 71296247 71296247) (.lf 94230789 94230789))) (.spC (.spT (.lf 70973522 70973522) (.lf 93804250 93804250)) (.spT (.lf 70661740 70661740) (.lf 93392173 93392173)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_153_p2 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 70360614 70360614) (.lf 92994181 92994181)) (.spT (.lf 70069875 70069875) (.lf 92609918 92609918))) (.spC (.spT (.lf 69789265 69789265) (.lf 92239042 92239042)) (.spT (.lf 69518540 69518540) (.lf 91881229 91881229)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_153_p3 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69257465 69257465) (.lf 91536173 91536173)) (.spT (.lf 69005821 69005821) (.lf 91203579 91203579))) (.spC (.spT (.lf 68763395 68763395) (.lf 90883170 90883170)) (.spT (.lf 68529987 68529987) (.lf 90574679 90574679)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_153 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 73085023 73085023) (.lf 96594978 96594978)) (.spT (.lf 72702782 72702782) (.lf 96089777 96089777))) (.spC (.spT (.lf 72333141 72333141) (.lf 95601230 95601230)) (.spT (.lf 71975734 71975734) (.lf 95128852 95128852)))) (.spC (.spC (.spT (.lf 71630213 71630213) (.lf 94672184 94672184)) (.spT (.lf 71296247 71296247) (.lf 94230789 94230789))) (.spC (.spT (.lf 70973522 70973522) (.lf 93804250 93804250)) (.spT (.lf 70661740 70661740) (.lf 93392173 93392173))))) (.spC (.spC (.spC (.spT (.lf 70360614 70360614) (.lf 92994181 92994181)) (.spT (.lf 70069875 70069875) (.lf 92609918 92609918))) (.spC (.spT (.lf 69789265 69789265) (.lf 92239042 92239042)) (.spT (.lf 69518540 69518540) (.lf 91881229 91881229)))) (.spC (.spC (.spT (.lf 69257465 69257465) (.lf 91536173 91536173)) (.spT (.lf 69005821 69005821) (.lf 91203579 91203579))) (.spC (.spT (.lf 68763395 68763395) (.lf 90883170 90883170)) (.spT (.lf 68529987 68529987) (.lf 90574679 90574679)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B1b_sub_153_p0 c4_B1b_sub_153_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B1b_sub_153_p2 c4_B1b_sub_153_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16285138 16794831) (.lf 22299625 22299625)) (.spT (.lf 16269266 16778959) (.lf 22276012 22276012))) (.spC (.spT (.lf 27966999 27966999) (.lf 30253796 31071318)) (.spT (.lf 27937385 27937385) (.lf 30224237 31041759)))) (.spT (.spC (.spT (.lf 16253363 16763353) (.lf 22252605 22252605)) (.spT (.lf 16237521 16747511) (.lf 22229403 22229403))) (.spC (.spT (.lf 27908029 27908029) (.lf 30180013 30997232)) (.spT (.lf 27878930 27878930) (.lf 30165262 30967731))))) (.spC (.spT (.spC (.spT (.lf 16221649 16719898) (.lf 22206404 22206404)) (.spT (.lf 16205838 16704087) (.lf 22183607 22183607))) (.spC (.spT (.lf 27850086 27850086) (.lf 30121125 30926004)) (.spT (.lf 27821495 27821495) (.lf 30106403 30896560)))) (.spT (.spC (.spT (.lf 16189997 16676551) (.lf 22161011 22161011)) (.spT (.lf 16174217 16660771) (.lf 22138615 22138615))) (.spC (.spT (.lf 27793157 27793157) (.lf 30062352 30854937)) (.spT (.lf 27765069 27765069) (.lf 30047659 30825551)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16240484 16663090) (.lf 22116417 22116417)) (.spT (.lf 16150570 16628830) (.lf 22094417 22094417))) (.spC (.spT (.lf 27737230 27737230) (.lf 30018401 30801590)) (.spT (.lf 27709638 27709638) (.lf 30003729 30772246)))) (.spT (.spC (.spT (.lf 16134783 16607245) (.lf 22072613 22072613)) (.spT (.lf 16119057 16582285) (.lf 22051003 22051003))) (.spC (.spT (.lf 27682292 27682292) (.lf 29959828 30728044)) (.spT (.lf 27655191 27655191) (.lf 29945185 30698758))))) (.spC (.spT (.spC (.spT (.lf 16103319 16573329) (.lf 22029587 22029587)) (.spT (.lf 16087624 16557634) (.lf 22008364 22008364))) (.spC (.spT (.lf 27628332 27628332) (.lf 29901406 30657377)) (.spT (.lf 27601715 27601715) (.lf 29886791 30628148)))) (.spT (.spC (.spT (.lf 16079742 16538036) (.lf 21987332 21987332)) (.spT (.lf 16064070 16522364) (.lf 21966491 21966491))) (.spC (.spT (.lf 27575338 27575338) (.lf 29857626 30601463)) (.spT (.lf 27549200 27549200) (.lf 29843033 30572277))))))) = true) ∧
    (evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16048130 16497278) (.lf 21945839 21945839)) (.spT (.lf 16040310 16480273) (.lf 21925374 21925374))) (.spC (.spT (.lf 27523299 27523299) (.lf 29813493 30535284)) (.spT (.lf 27497634 27497634) (.lf 29798928 30520719)))) (.spT (.spC (.spT (.lf 16032474 16482408) (.lf 21905097 21905097)) (.spT (.lf 16009034 16449793) (.lf 21885006 21885006))) (.spC (.spT (.lf 27472203 27472203) (.lf 29769856 30474744)) (.spT (.lf 27447006 27447006) (.lf 29740756 30445644))))) (.spC (.spT (.spC (.spT (.lf 16001149 16436205) (.lf 21865099 21865099)) (.spT (.lf 15977767 16412823) (.lf 21845377 21845377))) (.spC (.spT (.lf 27422040 27422040) (.lf 29711733 30409349)) (.spT (.lf 27397305 27397305) (.lf 29697218 30394835)))) (.spT (.spC (.spT (.lf 15969938 16402498) (.lf 21825837 21825837)) (.spT (.lf 15962156 16385576) (.lf 21806479 21806479))) (.spC (.spT (.lf 27372800 27372800) (.lf 29682725 30368321)) (.spT (.lf 27348522 27348522) (.lf 29653738 30339334)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15946628 16373599) (.lf 21787302 21787302)) (.spT (.lf 15931086 16358056) (.lf 21768305 21768305))) (.spC (.spT (.lf 27324471 27324471) (.lf 29624927 30305486)) (.spT (.lf 27300645 27300645) (.lf 29595982 30262069)))) (.spT (.spC (.spT (.lf 15923292 16338644) (.lf 21749486 21749486)) (.spT (.lf 15907772 16323124) (.lf 21730845 21730845))) (.spC (.spT (.lf 27277044 27277044) (.lf 29567122 30235692)) (.spT (.lf 27253666 27253666) (.lf 29552671 30206790))))) (.spC (.spT (.spC (.spT (.lf 15899993 16303761) (.lf 21712382 21712382)) (.spT (.lf 15884496 16288264) (.lf 21694094 21694094))) (.spC (.spT (.lf 27230510 27230510) (.lf 29538290 30180476)) (.spT (.lf 27207574 27207574) (.lf 29495000 30151616)))) (.spT (.spC (.spT (.lf 15876687 16274718) (.lf 21675981 21675981)) (.spT (.lf 15861220 16259251) (.lf 21658042 21658042))) (.spC (.spT (.lf 27184858 27184858) (.lf 29466224 30115692)) (.spT (.lf 27162360 27162360) (.lf 29466224 30086888))))))) = true) ∧
    (evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43755920 43755920) (.lf 48587031 50243043)) (.spT (.lf 43639726 43639726) (.lf 48468583 50077217))) (.spC (.spT (.lf 43525459 43525459) (.lf 48350413 49959047)) (.spT (.lf 43413088 43413088) (.lf 48232428 49817465)))) (.spC (.spC (.spT (.lf 43302587 43302587) (.lf 48114326 49675810)) (.spT (.lf 43193928 43193928) (.lf 47996916 49534919))) (.spC (.spT (.lf 43087085 43087085) (.lf 47903446 49441289)) (.spT (.lf 42982030 42982030) (.lf 47786608 49277716))))) (.spC (.spC (.spC (.spT (.lf 42878740 42878740) (.lf 47671973 49163099)) (.spT (.lf 42777189 42777189) (.lf 47578955 49023571))) (.spC (.spT (.lf 42677352 42677352) (.lf 47462681 48884089)) (.spT (.lf 42579208 42579208) (.lf 47370071 48791478)))) (.spC (.spC (.spT (.lf 42482732 42482732) (.lf 47278225 48676501)) (.spT (.lf 42387903 42387903) (.lf 47185975 48561189))) (.spC (.spT (.lf 42294698 42294698) (.lf 47070965 48446089)) (.spT (.lf 42203096 42203096) (.lf 47002081 48331282)))))) (.spC (.spC (.spC (.spC (.spT (.lf 42113077 42113077) (.lf 46912074 48218649)) (.spT (.lf 42024620 42024620) (.lf 46820583 48104285))) (.spC (.spT (.lf 41937706 41937706) (.lf 46729248 47990166)) (.spT (.lf 41852315 41852315) (.lf 46638069 47876192)))) (.spC (.spC (.spT (.lf 41768429 41768429) (.lf 46546911 47784990)) (.spT (.lf 41686029 41686029) (.lf 46478794 47671461))) (.spC (.spT (.lf 41605098 41605098) (.lf 46388048 47558076)) (.spT (.lf 41525618 41525618) (.lf 46297534 47467562))))) (.spC (.spC (.spC (.spT (.lf 41447572 41447572) (.lf 46229463 47376993)) (.spT (.lf 41370943 41370943) (.lf 46161810 47286789))) (.spC (.spT (.lf 41295716 41295716) (.lf 46071738 47196717)) (.spT (.lf 41221874 41221874) (.lf 46004283 47084292)))) (.spC (.spC (.spT (.lf 41149403 41149403) (.lf 45937058 46994779)) (.spT (.lf 41078286 41078286) (.lf 45847424 46905145))) (.spC (.spT (.lf 41008511 41008511) (.lf 45780396 46815730)) (.spT (.lf 40940062 40940062) (.lf 45713367 46726359))))))) = true) ∧
    (evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 73085023 73085023) (.lf 96594978 96594978)) (.spT (.lf 72702782 72702782) (.lf 96089777 96089777))) (.spC (.spT (.lf 72333141 72333141) (.lf 95601230 95601230)) (.spT (.lf 71975734 71975734) (.lf 95128852 95128852)))) (.spC (.spC (.spT (.lf 71630213 71630213) (.lf 94672184 94672184)) (.spT (.lf 71296247 71296247) (.lf 94230789 94230789))) (.spC (.spT (.lf 70973522 70973522) (.lf 93804250 93804250)) (.spT (.lf 70661740 70661740) (.lf 93392173 93392173))))) (.spC (.spC (.spC (.spT (.lf 70360614 70360614) (.lf 92994181 92994181)) (.spT (.lf 70069875 70069875) (.lf 92609918 92609918))) (.spC (.spT (.lf 69789265 69789265) (.lf 92239042 92239042)) (.spT (.lf 69518540 69518540) (.lf 91881229 91881229)))) (.spC (.spC (.spT (.lf 69257465 69257465) (.lf 91536173 91536173)) (.spT (.lf 69005821 69005821) (.lf 91203579 91203579))) (.spC (.spT (.lf 68763395 68763395) (.lf 90883170 90883170)) (.spT (.lf 68529987 68529987) (.lf 90574679 90574679)))))) = true) :=
  ⟨c4_B1b_sub_150, c4_B1b_sub_151, c4_B1b_sub_152, c4_B1b_sub_153⟩
