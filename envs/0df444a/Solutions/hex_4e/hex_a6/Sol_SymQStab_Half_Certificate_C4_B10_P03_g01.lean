-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B10_P03_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:45:42.654025+00:00
-- url     : https://prove2.me/submissions/fe1aee23-670a-457a-a24f-c22d99adc856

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

private theorem c4_B10_sub_92_p0 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15551782 18013726) (.lf 18262643 21152618)) (.spT (.lf 15551782 18049465) (.lf 18262643 21117018))) (.lf 28813458 33449435)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_92_p1 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15536602 18013532) (.lf 18244817 21078091)) (.spT (.lf 15521459 17927537) (.lf 18227035 21060308))) (.lf 28877299 33362906)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_92_p2 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15513862 17955438) (.lf 18218113 21015511)) (.spT (.lf 15513862 17928803) (.lf 18218113 20988877))) (.lf 28835033 33273467)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_92_p3 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15498712 17907598) (.lf 18200322 20964684)) (.spT (.lf 15491159 17873610) (.lf 18191452 20929205))) (.lf 28806873 33095365)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_92_p4 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15483595 17839230) (.lf 18182570 20893334)) (.spT (.lf 15610416 17877720) (.lf 18164848 20857890))) (.lf 28732950 33009140)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_92_p5 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15540719 17785430) (.lf 18166320 20836804)) (.spT (.lf 15533127 17751422) (.lf 18157445 20801305))) (.lf 28704904 32923079)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_92_p6 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15525546 17723041) (.lf 18148584 20771435)) (.spT (.lf 15517962 17697932) (.lf 18139718 20744838))) (.lf 28676879 32837045)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_92_p7 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15573596 17741857) (.lf 18122003 20714998)) (.spT (.lf 15502807 17715285) (.lf 18122003 20688426))) (.lf 28648874 32751110)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_92_p8 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15558402 17691013) (.lf 18104322 20661254)) (.spT (.lf 15487682 17655619) (.lf 18104322 20625859))) (.lf 28620923 32631127)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_92_p9 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15480120 17628673) (.lf 18095482 20597463)) (.spT (.lf 15401906 17594763) (.lf 18086642 20562103))) (.lf 28592973 32545404)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_92_p10 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15400648 17573689) (.lf 18085164 20540787)) (.spT (.lf 15385637 17550141) (.lf 18067537 20514346))) (.lf 28579025 32474086)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_92_p11 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15385615 17521800) (.lf 18067512 20486001)) (.spT (.lf 15370620 17489469) (.lf 18049902 20450781))) (.lf 28596666 32388530)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_92_p12 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15370598 17462217) (.lf 18049876 20423525)) (.spT (.lf 15363107 17437272) (.lf 18041080 20397136))) (.lf 28568753 32268945)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_92_p13 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15355609 17417379) (.lf 18032275 20375799)) (.spT (.lf 15348122 17383654) (.lf 18023483 20340632))) (.lf 28554810 32197854)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_92_p14 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15348108 17365259) (.lf 18023466 20322234)) (.spT (.lf 15348108 17338909) (.lf 18023466 20295884))) (.lf 28526951 32123972)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_92_p15 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15333138 17311664) (.lf 18005886 20265755)) (.spT (.lf 15325662 17286767) (.lf 17997107 20239418))) (.lf 28513022 32052951)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_92 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15551782 18013726) (.lf 18262643 21152618)) (.spT (.lf 15551782 18049465) (.lf 18262643 21117018))) (.lf 28813458 33449435)) (.spT (.spC (.spT (.lf 15536602 18013532) (.lf 18244817 21078091)) (.spT (.lf 15521459 17927537) (.lf 18227035 21060308))) (.lf 28877299 33362906))) (.spC (.spT (.spC (.spT (.lf 15513862 17955438) (.lf 18218113 21015511)) (.spT (.lf 15513862 17928803) (.lf 18218113 20988877))) (.lf 28835033 33273467)) (.spT (.spC (.spT (.lf 15498712 17907598) (.lf 18200322 20964684)) (.spT (.lf 15491159 17873610) (.lf 18191452 20929205))) (.lf 28806873 33095365)))) (.spC (.spC (.spT (.spC (.spT (.lf 15483595 17839230) (.lf 18182570 20893334)) (.spT (.lf 15610416 17877720) (.lf 18164848 20857890))) (.lf 28732950 33009140)) (.spT (.spC (.spT (.lf 15540719 17785430) (.lf 18166320 20836804)) (.spT (.lf 15533127 17751422) (.lf 18157445 20801305))) (.lf 28704904 32923079))) (.spC (.spT (.spC (.spT (.lf 15525546 17723041) (.lf 18148584 20771435)) (.spT (.lf 15517962 17697932) (.lf 18139718 20744838))) (.lf 28676879 32837045)) (.spT (.spC (.spT (.lf 15573596 17741857) (.lf 18122003 20714998)) (.spT (.lf 15502807 17715285) (.lf 18122003 20688426))) (.lf 28648874 32751110))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15558402 17691013) (.lf 18104322 20661254)) (.spT (.lf 15487682 17655619) (.lf 18104322 20625859))) (.lf 28620923 32631127)) (.spT (.spC (.spT (.lf 15480120 17628673) (.lf 18095482 20597463)) (.spT (.lf 15401906 17594763) (.lf 18086642 20562103))) (.lf 28592973 32545404))) (.spC (.spT (.spC (.spT (.lf 15400648 17573689) (.lf 18085164 20540787)) (.spT (.lf 15385637 17550141) (.lf 18067537 20514346))) (.lf 28579025 32474086)) (.spT (.spC (.spT (.lf 15385615 17521800) (.lf 18067512 20486001)) (.spT (.lf 15370620 17489469) (.lf 18049902 20450781))) (.lf 28596666 32388530)))) (.spC (.spC (.spT (.spC (.spT (.lf 15370598 17462217) (.lf 18049876 20423525)) (.spT (.lf 15363107 17437272) (.lf 18041080 20397136))) (.lf 28568753 32268945)) (.spT (.spC (.spT (.lf 15355609 17417379) (.lf 18032275 20375799)) (.spT (.lf 15348122 17383654) (.lf 18023483 20340632))) (.lf 28554810 32197854))) (.spC (.spT (.spC (.spT (.lf 15348108 17365259) (.lf 18023466 20322234)) (.spT (.lf 15348108 17338909) (.lf 18023466 20295884))) (.lf 28526951 32123972)) (.spT (.spC (.spT (.lf 15333138 17311664) (.lf 18005886 20265755)) (.spT (.lf 15325662 17286767) (.lf 17997107 20239418))) (.lf 28513022 32052951)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩) (by decide +kernel) c4_B10_sub_92_p0 c4_B10_sub_92_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩) (by decide +kernel) c4_B10_sub_92_p2 c4_B10_sub_92_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩) (by decide +kernel) c4_B10_sub_92_p4 c4_B10_sub_92_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩) (by decide +kernel) c4_B10_sub_92_p6 c4_B10_sub_92_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩) (by decide +kernel) c4_B10_sub_92_p8 c4_B10_sub_92_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩) (by decide +kernel) c4_B10_sub_92_p10 c4_B10_sub_92_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩) (by decide +kernel) c4_B10_sub_92_p12 c4_B10_sub_92_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩) (by decide +kernel) c4_B10_sub_92_p14 c4_B10_sub_92_p15))))

private theorem c4_B10_sub_93_p0 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40423200 48297677) (.lf 45789111 54736770)) (.spT (.lf 40274743 48039109) (.lf 45722103 54558081))) (.spC (.spT (.lf 40215718 47869974) (.lf 45655094 54379392)) (.spT (.lf 40137248 47748964) (.lf 45566011 54156684)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_93_p1 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40098204 47577766) (.lf 45521686 53979253)) (.spT (.lf 40019963 47412611) (.lf 45432863 53801608))) (.spC (.spT (.lf 39961454 47222468) (.lf 45366441 53602124)) (.spT (.lf 39902946 47032542) (.lf 45300018 53402857)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_93_p2 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39844414 46953697) (.lf 45233570 53226321)) (.spT (.lf 39786077 46786273) (.lf 45167342 53049713))) (.spC (.spT (.lf 39815885 46707015) (.lf 45101179 52873192)) (.spT (.lf 39777021 46536943) (.lf 45057156 52697102)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_93_p3 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39719065 46370599) (.lf 44991508 52521781)) (.spT (.lf 39680315 46222970) (.lf 44947614 52368152))) (.spC (.spT (.lf 39622227 46056561) (.lf 44881815 52192746)) (.spT (.lf 39583553 45909220) (.lf 44838007 52039417)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_93_p4 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39526657 45745728) (.lf 44773558 51867113)) (.spT (.lf 39488094 45598815) (.lf 44729877 51714228))) (.spC (.spT (.lf 39449503 45451778) (.lf 44686163 51561215)) (.spT (.lf 39410997 45305080) (.lf 44642546 51408553)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_93_p5 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39372444 45158282) (.lf 44598875 51255785)) (.spT (.lf 39314826 45014917) (.lf 44533608 51103496))) (.spC (.spT (.lf 39276451 44868698) (.lf 44490139 50951334)) (.spT (.lf 39170430 44806527) (.lf 44468426 50799343)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_93_p6 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39132298 44681992) (.lf 44425136 50668973)) (.spT (.lf 39161644 44538988) (.lf 44360092 50517203))) (.spC (.spT (.lf 39055858 44411754) (.lf 44338358 50387041)) (.spT (.lf 39017755 44266185) (.lf 44295101 50235642)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_93_p7 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38979726 44142168) (.lf 44251928 50105807)) (.spT (.lf 38960693 44015435) (.lf 44230321 49976162))) (.spC (.spT (.lf 38965834 43913340) (.lf 44187170 49825100)) (.spT (.lf 38903677 43765218) (.lf 44165594 49717222)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_93 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40423200 48297677) (.lf 45789111 54736770)) (.spT (.lf 40274743 48039109) (.lf 45722103 54558081))) (.spC (.spT (.lf 40215718 47869974) (.lf 45655094 54379392)) (.spT (.lf 40137248 47748964) (.lf 45566011 54156684)))) (.spC (.spC (.spT (.lf 40098204 47577766) (.lf 45521686 53979253)) (.spT (.lf 40019963 47412611) (.lf 45432863 53801608))) (.spC (.spT (.lf 39961454 47222468) (.lf 45366441 53602124)) (.spT (.lf 39902946 47032542) (.lf 45300018 53402857))))) (.spC (.spC (.spC (.spT (.lf 39844414 46953697) (.lf 45233570 53226321)) (.spT (.lf 39786077 46786273) (.lf 45167342 53049713))) (.spC (.spT (.lf 39815885 46707015) (.lf 45101179 52873192)) (.spT (.lf 39777021 46536943) (.lf 45057156 52697102)))) (.spC (.spC (.spT (.lf 39719065 46370599) (.lf 44991508 52521781)) (.spT (.lf 39680315 46222970) (.lf 44947614 52368152))) (.spC (.spT (.lf 39622227 46056561) (.lf 44881815 52192746)) (.spT (.lf 39583553 45909220) (.lf 44838007 52039417)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39526657 45745728) (.lf 44773558 51867113)) (.spT (.lf 39488094 45598815) (.lf 44729877 51714228))) (.spC (.spT (.lf 39449503 45451778) (.lf 44686163 51561215)) (.spT (.lf 39410997 45305080) (.lf 44642546 51408553)))) (.spC (.spC (.spT (.lf 39372444 45158282) (.lf 44598875 51255785)) (.spT (.lf 39314826 45014917) (.lf 44533608 51103496))) (.spC (.spT (.lf 39276451 44868698) (.lf 44490139 50951334)) (.spT (.lf 39170430 44806527) (.lf 44468426 50799343))))) (.spC (.spC (.spC (.spT (.lf 39132298 44681992) (.lf 44425136 50668973)) (.spT (.lf 39161644 44538988) (.lf 44360092 50517203))) (.spC (.spT (.lf 39055858 44411754) (.lf 44338358 50387041)) (.spT (.lf 39017755 44266185) (.lf 44295101 50235642)))) (.spC (.spC (.spT (.lf 38979726 44142168) (.lf 44251928 50105807)) (.spT (.lf 38960693 44015435) (.lf 44230321 49976162))) (.spC (.spT (.lf 38965834 43913340) (.lf 44187170 49825100)) (.spT (.lf 38903677 43765218) (.lf 44165594 49717222))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B10_sub_93_p0 c4_B10_sub_93_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B10_sub_93_p2 c4_B10_sub_93_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B10_sub_93_p4 c4_B10_sub_93_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B10_sub_93_p6 c4_B10_sub_93_p7)))

private theorem c4_B10_sub_94_p0 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67219683 80434239) (.lf 78219267 93572631)) (.spT (.lf 66957618 80027442) (.lf 77914319 92810260))) (.spC (.spT (.lf 66761515 79418312) (.lf 77686127 92163692)) (.spT (.lf 66566306 78811981) (.lf 77458975 91520094)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_94_p1 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66372547 78246963) (.lf 77233509 90918086)) (.spT (.lf 66243039 77668889) (.lf 77082809 90315288))) (.spC (.spT (.lf 66049409 77105111) (.lf 76857494 89714544)) (.spT (.lf 65888312 76573494) (.lf 76670036 89152172)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_94_p2 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66027840 76346395) (.lf 76484738 88595904)) (.spT (.lf 65899005 75847961) (.lf 76335499 88073569))) (.spC (.spT (.lf 65589609 75319142) (.lf 76149388 87514942)) (.spT (.lf 65493578 75002376) (.lf 76037895 87031808)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_94_p3 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65365783 74506557) (.lf 75889526 86512517)) (.spT (.lf 65238240 74085751) (.lf 75741449 86068285))) (.spC (.spT (.lf 65110946 73739516) (.lf 75593660 85551026)) (.spT (.lf 65047423 73308540) (.lf 75519910 85108526)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_94 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 67219683 80434239) (.lf 78219267 93572631)) (.spT (.lf 66957618 80027442) (.lf 77914319 92810260))) (.spC (.spT (.lf 66761515 79418312) (.lf 77686127 92163692)) (.spT (.lf 66566306 78811981) (.lf 77458975 91520094)))) (.spC (.spC (.spT (.lf 66372547 78246963) (.lf 77233509 90918086)) (.spT (.lf 66243039 77668889) (.lf 77082809 90315288))) (.spC (.spT (.lf 66049409 77105111) (.lf 76857494 89714544)) (.spT (.lf 65888312 76573494) (.lf 76670036 89152172))))) (.spC (.spC (.spC (.spT (.lf 66027840 76346395) (.lf 76484738 88595904)) (.spT (.lf 65899005 75847961) (.lf 76335499 88073569))) (.spC (.spT (.lf 65589609 75319142) (.lf 76149388 87514942)) (.spT (.lf 65493578 75002376) (.lf 76037895 87031808)))) (.spC (.spC (.spT (.lf 65365783 74506557) (.lf 75889526 86512517)) (.spT (.lf 65238240 74085751) (.lf 75741449 86068285))) (.spC (.spT (.lf 65110946 73739516) (.lf 75593660 85551026)) (.spT (.lf 65047423 73308540) (.lf 75519910 85108526)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B10_sub_94_p0 c4_B10_sub_94_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B10_sub_94_p2 c4_B10_sub_94_p3))

private theorem c4_B10_sub_95_p0 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 121378042 144858426) (.lf 142535682 170470307)) (.spT (.lf 120551538 142537065) (.lf 141565109 167974546))) (.spC (.spT (.lf 119414663 140868836) (.lf 140876284 165632246)) (.spT (.lf 119380905 138931809) (.lf 140190421 163574656)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_95_p1 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 118801913 137012228) (.lf 139510503 161535558)) (.spT (.lf 117795909 135204183) (.lf 138966602 159631906))) (.spC (.spT (.lf 117336662 133943896) (.lf 138424818 157735661)) (.spT (.lf 117417823 132821344) (.lf 137885150 155981741)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_95 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 121378042 144858426) (.lf 142535682 170470307)) (.spT (.lf 120551538 142537065) (.lf 141565109 167974546))) (.spC (.spT (.lf 119414663 140868836) (.lf 140876284 165632246)) (.spT (.lf 119380905 138931809) (.lf 140190421 163574656)))) (.spC (.spC (.spT (.lf 118801913 137012228) (.lf 139510503 161535558)) (.spT (.lf 117795909 135204183) (.lf 138966602 159631906))) (.spC (.spT (.lf 117336662 133943896) (.lf 138424818 157735661)) (.spT (.lf 117417823 132821344) (.lf 137885150 155981741))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B10_sub_95_p0 c4_B10_sub_95_p1)

private theorem c4_B10_sub_96_p0 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 227178328 271067550) (.lf 227178328 271067550)) (.lf 269248389 321551623)) (.spT (.spC (.lf 224531591 263810465) (.lf 224531591 263810465)) (.lf 266111515 313186625))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_96_p1 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 222790136 256954933) (.lf 222790136 256954933)) (.lf 305305001 352878464)) (.spT (.spC (.lf 221056361 251163642) (.lf 221056361 251163642)) (.lf 302929087 345317277))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_96 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 227178328 271067550) (.lf 227178328 271067550)) (.lf 269248389 321551623)) (.spT (.spC (.lf 224531591 263810465) (.lf 224531591 263810465)) (.lf 266111515 313186625))) (.spC (.spT (.spC (.lf 222790136 256954933) (.lf 222790136 256954933)) (.lf 305305001 352878464)) (.spT (.spC (.lf 221056361 251163642) (.lf 221056361 251163642)) (.lf 302929087 345317277)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B10_sub_96_p0 c4_B10_sub_96_p1)

theorem c4_B10_sub_97 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 432898004 516137269) (.spT (.lf 390130286 460501626) (.lf 431418372 509373238))) (.lf 595989810 712451480)) (.spT (.spC (.lf 427340490 490904521) (.spT (.lf 384178357 438595478) (.lf 424836542 485061975))) (.lf 585614746 676876771))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_98 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 754686736 907499546) (.lf 832757777 1001835388)) (.spT (.lf 742997493 860580399) (.lf 819859302 951853798))) (.spC (.lf 1126118861 1338686885) (.lf 1126118861 1338686885))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15551782 18013726) (.lf 18262643 21152618)) (.spT (.lf 15551782 18049465) (.lf 18262643 21117018))) (.lf 28813458 33449435)) (.spT (.spC (.spT (.lf 15536602 18013532) (.lf 18244817 21078091)) (.spT (.lf 15521459 17927537) (.lf 18227035 21060308))) (.lf 28877299 33362906))) (.spC (.spT (.spC (.spT (.lf 15513862 17955438) (.lf 18218113 21015511)) (.spT (.lf 15513862 17928803) (.lf 18218113 20988877))) (.lf 28835033 33273467)) (.spT (.spC (.spT (.lf 15498712 17907598) (.lf 18200322 20964684)) (.spT (.lf 15491159 17873610) (.lf 18191452 20929205))) (.lf 28806873 33095365)))) (.spC (.spC (.spT (.spC (.spT (.lf 15483595 17839230) (.lf 18182570 20893334)) (.spT (.lf 15610416 17877720) (.lf 18164848 20857890))) (.lf 28732950 33009140)) (.spT (.spC (.spT (.lf 15540719 17785430) (.lf 18166320 20836804)) (.spT (.lf 15533127 17751422) (.lf 18157445 20801305))) (.lf 28704904 32923079))) (.spC (.spT (.spC (.spT (.lf 15525546 17723041) (.lf 18148584 20771435)) (.spT (.lf 15517962 17697932) (.lf 18139718 20744838))) (.lf 28676879 32837045)) (.spT (.spC (.spT (.lf 15573596 17741857) (.lf 18122003 20714998)) (.spT (.lf 15502807 17715285) (.lf 18122003 20688426))) (.lf 28648874 32751110))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15558402 17691013) (.lf 18104322 20661254)) (.spT (.lf 15487682 17655619) (.lf 18104322 20625859))) (.lf 28620923 32631127)) (.spT (.spC (.spT (.lf 15480120 17628673) (.lf 18095482 20597463)) (.spT (.lf 15401906 17594763) (.lf 18086642 20562103))) (.lf 28592973 32545404))) (.spC (.spT (.spC (.spT (.lf 15400648 17573689) (.lf 18085164 20540787)) (.spT (.lf 15385637 17550141) (.lf 18067537 20514346))) (.lf 28579025 32474086)) (.spT (.spC (.spT (.lf 15385615 17521800) (.lf 18067512 20486001)) (.spT (.lf 15370620 17489469) (.lf 18049902 20450781))) (.lf 28596666 32388530)))) (.spC (.spC (.spT (.spC (.spT (.lf 15370598 17462217) (.lf 18049876 20423525)) (.spT (.lf 15363107 17437272) (.lf 18041080 20397136))) (.lf 28568753 32268945)) (.spT (.spC (.spT (.lf 15355609 17417379) (.lf 18032275 20375799)) (.spT (.lf 15348122 17383654) (.lf 18023483 20340632))) (.lf 28554810 32197854))) (.spC (.spT (.spC (.spT (.lf 15348108 17365259) (.lf 18023466 20322234)) (.spT (.lf 15348108 17338909) (.lf 18023466 20295884))) (.lf 28526951 32123972)) (.spT (.spC (.spT (.lf 15333138 17311664) (.lf 18005886 20265755)) (.spT (.lf 15325662 17286767) (.lf 17997107 20239418))) (.lf 28513022 32052951)))))) = true) ∧
    (evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40423200 48297677) (.lf 45789111 54736770)) (.spT (.lf 40274743 48039109) (.lf 45722103 54558081))) (.spC (.spT (.lf 40215718 47869974) (.lf 45655094 54379392)) (.spT (.lf 40137248 47748964) (.lf 45566011 54156684)))) (.spC (.spC (.spT (.lf 40098204 47577766) (.lf 45521686 53979253)) (.spT (.lf 40019963 47412611) (.lf 45432863 53801608))) (.spC (.spT (.lf 39961454 47222468) (.lf 45366441 53602124)) (.spT (.lf 39902946 47032542) (.lf 45300018 53402857))))) (.spC (.spC (.spC (.spT (.lf 39844414 46953697) (.lf 45233570 53226321)) (.spT (.lf 39786077 46786273) (.lf 45167342 53049713))) (.spC (.spT (.lf 39815885 46707015) (.lf 45101179 52873192)) (.spT (.lf 39777021 46536943) (.lf 45057156 52697102)))) (.spC (.spC (.spT (.lf 39719065 46370599) (.lf 44991508 52521781)) (.spT (.lf 39680315 46222970) (.lf 44947614 52368152))) (.spC (.spT (.lf 39622227 46056561) (.lf 44881815 52192746)) (.spT (.lf 39583553 45909220) (.lf 44838007 52039417)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39526657 45745728) (.lf 44773558 51867113)) (.spT (.lf 39488094 45598815) (.lf 44729877 51714228))) (.spC (.spT (.lf 39449503 45451778) (.lf 44686163 51561215)) (.spT (.lf 39410997 45305080) (.lf 44642546 51408553)))) (.spC (.spC (.spT (.lf 39372444 45158282) (.lf 44598875 51255785)) (.spT (.lf 39314826 45014917) (.lf 44533608 51103496))) (.spC (.spT (.lf 39276451 44868698) (.lf 44490139 50951334)) (.spT (.lf 39170430 44806527) (.lf 44468426 50799343))))) (.spC (.spC (.spC (.spT (.lf 39132298 44681992) (.lf 44425136 50668973)) (.spT (.lf 39161644 44538988) (.lf 44360092 50517203))) (.spC (.spT (.lf 39055858 44411754) (.lf 44338358 50387041)) (.spT (.lf 39017755 44266185) (.lf 44295101 50235642)))) (.spC (.spC (.spT (.lf 38979726 44142168) (.lf 44251928 50105807)) (.spT (.lf 38960693 44015435) (.lf 44230321 49976162))) (.spC (.spT (.lf 38965834 43913340) (.lf 44187170 49825100)) (.spT (.lf 38903677 43765218) (.lf 44165594 49717222))))))) = true) ∧
    (evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 67219683 80434239) (.lf 78219267 93572631)) (.spT (.lf 66957618 80027442) (.lf 77914319 92810260))) (.spC (.spT (.lf 66761515 79418312) (.lf 77686127 92163692)) (.spT (.lf 66566306 78811981) (.lf 77458975 91520094)))) (.spC (.spC (.spT (.lf 66372547 78246963) (.lf 77233509 90918086)) (.spT (.lf 66243039 77668889) (.lf 77082809 90315288))) (.spC (.spT (.lf 66049409 77105111) (.lf 76857494 89714544)) (.spT (.lf 65888312 76573494) (.lf 76670036 89152172))))) (.spC (.spC (.spC (.spT (.lf 66027840 76346395) (.lf 76484738 88595904)) (.spT (.lf 65899005 75847961) (.lf 76335499 88073569))) (.spC (.spT (.lf 65589609 75319142) (.lf 76149388 87514942)) (.spT (.lf 65493578 75002376) (.lf 76037895 87031808)))) (.spC (.spC (.spT (.lf 65365783 74506557) (.lf 75889526 86512517)) (.spT (.lf 65238240 74085751) (.lf 75741449 86068285))) (.spC (.spT (.lf 65110946 73739516) (.lf 75593660 85551026)) (.spT (.lf 65047423 73308540) (.lf 75519910 85108526)))))) = true) ∧
    (evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 121378042 144858426) (.lf 142535682 170470307)) (.spT (.lf 120551538 142537065) (.lf 141565109 167974546))) (.spC (.spT (.lf 119414663 140868836) (.lf 140876284 165632246)) (.spT (.lf 119380905 138931809) (.lf 140190421 163574656)))) (.spC (.spC (.spT (.lf 118801913 137012228) (.lf 139510503 161535558)) (.spT (.lf 117795909 135204183) (.lf 138966602 159631906))) (.spC (.spT (.lf 117336662 133943896) (.lf 138424818 157735661)) (.spT (.lf 117417823 132821344) (.lf 137885150 155981741))))) = true) ∧
    (evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 227178328 271067550) (.lf 227178328 271067550)) (.lf 269248389 321551623)) (.spT (.spC (.lf 224531591 263810465) (.lf 224531591 263810465)) (.lf 266111515 313186625))) (.spC (.spT (.spC (.lf 222790136 256954933) (.lf 222790136 256954933)) (.lf 305305001 352878464)) (.spT (.spC (.lf 221056361 251163642) (.lf 221056361 251163642)) (.lf 302929087 345317277)))) = true) ∧
    (evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 432898004 516137269) (.spT (.lf 390130286 460501626) (.lf 431418372 509373238))) (.lf 595989810 712451480)) (.spT (.spC (.lf 427340490 490904521) (.spT (.lf 384178357 438595478) (.lf 424836542 485061975))) (.lf 585614746 676876771))) = true) ∧
    (evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 754686736 907499546) (.lf 832757777 1001835388)) (.spT (.lf 742997493 860580399) (.lf 819859302 951853798))) (.spC (.lf 1126118861 1338686885) (.lf 1126118861 1338686885))) = true) :=
  ⟨c4_B10_sub_92, c4_B10_sub_93, c4_B10_sub_94, c4_B10_sub_95, c4_B10_sub_96, c4_B10_sub_97, c4_B10_sub_98⟩
