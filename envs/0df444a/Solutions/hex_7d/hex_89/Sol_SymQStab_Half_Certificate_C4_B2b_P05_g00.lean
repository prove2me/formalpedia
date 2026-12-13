-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P05_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:50:45.289565+00:00
-- url     : https://prove2.me/submissions/f13adb54-eac7-4694-b5c2-720e593b3c14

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
import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

private theorem c4_B2b_sub_96_p0 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15294432 16673567) (.lf 17878423 19467071)) (.spT (.lf 15279481 16641345) (.lf 17860946 19432118))) (.spC (.lf 28147821 30653237) (.lf 28147821 30653237))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_96_p1 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15249639 16611068) (.lf 17826062 19396390)) (.spT (.lf 15227235 16580241) (.lf 17799872 19361471))) (.spC (.lf 28120360 30681488) (.lf 28120360 30681488))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_96_p2 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15210160 16553166) (.lf 17779912 19331277)) (.spT (.lf 15187912 16453203) (.lf 17753906 19296602))) (.spC (.lf 28155184 30603211) (.lf 28127689 30589463))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_96_p3 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15173091 16428124) (.lf 17736581 19268748)) (.spT (.lf 15150875 16397658) (.lf 21436051 21436051))) (.spC (.lf 28113981 30550155) (.spT (.lf 26925622 26925622) (.lf 28100254 30550155)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_96_p4 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15066936 16370013) (.lf 21411839 21411839)) (.spT (.lf 15044854 16339592) (.lf 21387970 21387970))) (.spC (.spT (.lf 26906676 26906676) (.lf 28086459 30513267)) (.spT (.lf 26888106 26888106) (.lf 28086459 30499559)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_96_p5 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15030187 16320739) (.lf 21364441 21364441)) (.spT (.lf 15008138 16298993) (.lf 21341247 21341247))) (.spC (.spT (.lf 26869908 26869908) (.lf 28059044 30476536)) (.spT (.lf 26852078 26852078) (.lf 28059044 30462849)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_96_p6 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14998096 16267441) (.lf 21318386 21318386)) (.spT (.lf 14968888 16238635) (.lf 21295853 21295853))) (.spC (.spT (.lf 26834611 26834611) (.lf 28052341 30433214)) (.spT (.lf 26817505 26817505) (.lf 28052341 30419503)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_96_p7 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14954277 16219518) (.lf 21273645 21273645)) (.spT (.lf 14939688 16187997) (.lf 21251758 21251758))) (.spC (.spT (.lf 26800755 26800755) (.lf 28038657 30396806)) (.spT (.lf 26784359 26784359) (.lf 28024960 30369412)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_96 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15294432 16673567) (.lf 17878423 19467071)) (.spT (.lf 15279481 16641345) (.lf 17860946 19432118))) (.spC (.lf 28147821 30653237) (.lf 28147821 30653237))) (.spT (.spC (.spT (.lf 15249639 16611068) (.lf 17826062 19396390)) (.spT (.lf 15227235 16580241) (.lf 17799872 19361471))) (.spC (.lf 28120360 30681488) (.lf 28120360 30681488)))) (.spC (.spT (.spC (.spT (.lf 15210160 16553166) (.lf 17779912 19331277)) (.spT (.lf 15187912 16453203) (.lf 17753906 19296602))) (.spC (.lf 28155184 30603211) (.lf 28127689 30589463))) (.spT (.spC (.spT (.lf 15173091 16428124) (.lf 17736581 19268748)) (.spT (.lf 15150875 16397658) (.lf 21436051 21436051))) (.spC (.lf 28113981 30550155) (.spT (.lf 26925622 26925622) (.lf 28100254 30550155)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15066936 16370013) (.lf 21411839 21411839)) (.spT (.lf 15044854 16339592) (.lf 21387970 21387970))) (.spC (.spT (.lf 26906676 26906676) (.lf 28086459 30513267)) (.spT (.lf 26888106 26888106) (.lf 28086459 30499559)))) (.spT (.spC (.spT (.lf 15030187 16320739) (.lf 21364441 21364441)) (.spT (.lf 15008138 16298993) (.lf 21341247 21341247))) (.spC (.spT (.lf 26869908 26869908) (.lf 28059044 30476536)) (.spT (.lf 26852078 26852078) (.lf 28059044 30462849))))) (.spC (.spT (.spC (.spT (.lf 14998096 16267441) (.lf 21318386 21318386)) (.spT (.lf 14968888 16238635) (.lf 21295853 21295853))) (.spC (.spT (.lf 26834611 26834611) (.lf 28052341 30433214)) (.spT (.lf 26817505 26817505) (.lf 28052341 30419503)))) (.spT (.spC (.spT (.lf 14954277 16219518) (.lf 21273645 21273645)) (.spT (.lf 14939688 16187997) (.lf 21251758 21251758))) (.spC (.spT (.lf 26800755 26800755) (.lf 28038657 30396806)) (.spT (.lf 26784359 26784359) (.lf 28024960 30369412))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) c4_B2b_sub_96_p0 c4_B2b_sub_96_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) c4_B2b_sub_96_p2 c4_B2b_sub_96_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) c4_B2b_sub_96_p4 c4_B2b_sub_96_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) c4_B2b_sub_96_p6 c4_B2b_sub_96_p7)))

private theorem c4_B2b_sub_97_p0 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14925289 16095024) (.lf 21230190 21230190)) (.spT (.lf 14903437 16065019) (.lf 21208936 21208936))) (.spC (.spT (.lf 26768311 26768311) (.lf 28025318 30358170)) (.spT (.lf 26752609 26752609) (.lf 28011641 30344493)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_97_p1 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14888890 16046052) (.lf 21187994 21187994)) (.spT (.lf 14874336 16023219) (.lf 21167360 21167360))) (.spC (.spT (.lf 26737250 26737250) (.lf 28011628 30321825)) (.spT (.lf 26722229 26722229) (.lf 27997963 30308161)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_97_p2 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14859817 15995738) (.lf 21147031 21147031)) (.spT (.lf 14845277 15972928) (.lf 21127005 21127005))) (.spC (.spT (.lf 26707544 26707544) (.lf 27984286 30271851)) (.spT (.lf 26693190 26693190) (.lf 27984286 30271851)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_97_p3 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14820520 15955149) (.lf 21107276 21107276)) (.spT (.lf 14806075 15924007) (.lf 21087844 21087844))) (.spC (.spT (.lf 26679166 26679166) (.lf 27977326 30253152)) (.spT (.lf 26665468 26665468) (.lf 27977326 30225804)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_97_p4 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 14791634 15905015) (.lf 14791634 15905015)) (.lf 21068704 21068704)) (.spT (.lf 14709417 15882376) (.lf 21049855 21049855))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_97_p5 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26652092 26652092) (.lf 27963698 30216899)) (.spT (.lf 26639036 26639036) (.lf 27963698 30203238))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_97_p6 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14695060 15854982) (.lf 21031292 21031292)) (.spT (.spC (.lf 14680709 15832365) (.lf 14680709 15832365)) (.lf 21013014 21013014))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_97_p7 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26626297 26626297) (.lf 27963698 30194343)) (.spT (.lf 26613871 26613871) (.lf 27950050 30167048))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_97_p8 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 14602393 15815348) (.lf 14602393 15815348)) (.lf 20995017 20995017)) (.spT (.spC (.lf 14581096 15785835) (.lf 14581096 15785835)) (.lf 20977298 20977298))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_97_p9 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26601756 26601756) (.lf 27950030 30155548)) (.spT (.lf 26589948 26589948) (.lf 27950030 30141914))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_97_p10 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 14577397 15770379) (.lf 14591633 15713436)) (.lf 20959856 20959856)) (.spT (.spC (.lf 14591577 15705129) (.lf 14563133 15747795)) (.lf 20942686 20942686))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_97_p11 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26578445 26578445) (.lf 27936383 30122183)) (.spT (.lf 26567245 26567245) (.lf 27936383 30122183))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_97 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14925289 16095024) (.lf 21230190 21230190)) (.spT (.lf 14903437 16065019) (.lf 21208936 21208936))) (.spC (.spT (.lf 26768311 26768311) (.lf 28025318 30358170)) (.spT (.lf 26752609 26752609) (.lf 28011641 30344493)))) (.spT (.spC (.spT (.lf 14888890 16046052) (.lf 21187994 21187994)) (.spT (.lf 14874336 16023219) (.lf 21167360 21167360))) (.spC (.spT (.lf 26737250 26737250) (.lf 28011628 30321825)) (.spT (.lf 26722229 26722229) (.lf 27997963 30308161))))) (.spC (.spT (.spC (.spT (.lf 14859817 15995738) (.lf 21147031 21147031)) (.spT (.lf 14845277 15972928) (.lf 21127005 21127005))) (.spC (.spT (.lf 26707544 26707544) (.lf 27984286 30271851)) (.spT (.lf 26693190 26693190) (.lf 27984286 30271851)))) (.spT (.spC (.spT (.lf 14820520 15955149) (.lf 21107276 21107276)) (.spT (.lf 14806075 15924007) (.lf 21087844 21087844))) (.spC (.spT (.lf 26679166 26679166) (.lf 27977326 30253152)) (.spT (.lf 26665468 26665468) (.lf 27977326 30225804)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 14791634 15905015) (.lf 14791634 15905015)) (.lf 21068704 21068704)) (.spT (.lf 14709417 15882376) (.lf 21049855 21049855))) (.spC (.spT (.lf 26652092 26652092) (.lf 27963698 30216899)) (.spT (.lf 26639036 26639036) (.lf 27963698 30203238)))) (.spT (.spC (.spT (.lf 14695060 15854982) (.lf 21031292 21031292)) (.spT (.spC (.lf 14680709 15832365) (.lf 14680709 15832365)) (.lf 21013014 21013014))) (.spC (.spT (.lf 26626297 26626297) (.lf 27963698 30194343)) (.spT (.lf 26613871 26613871) (.lf 27950050 30167048))))) (.spC (.spT (.spC (.spT (.spC (.lf 14602393 15815348) (.lf 14602393 15815348)) (.lf 20995017 20995017)) (.spT (.spC (.lf 14581096 15785835) (.lf 14581096 15785835)) (.lf 20977298 20977298))) (.spC (.spT (.lf 26601756 26601756) (.lf 27950030 30155548)) (.spT (.lf 26589948 26589948) (.lf 27950030 30141914)))) (.spT (.spC (.spT (.spC (.lf 14577397 15770379) (.lf 14591633 15713436)) (.lf 20959856 20959856)) (.spT (.spC (.lf 14591577 15705129) (.lf 14563133 15747795)) (.lf 20942686 20942686))) (.spC (.spT (.lf 26578445 26578445) (.lf 27936383 30122183)) (.spT (.lf 26567245 26567245) (.lf 27936383 30122183))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) c4_B2b_sub_97_p0 c4_B2b_sub_97_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) c4_B2b_sub_97_p2 c4_B2b_sub_97_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2b_sub_97_p4 c4_B2b_sub_97_p5) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2b_sub_97_p6 c4_B2b_sub_97_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2b_sub_97_p8 c4_B2b_sub_97_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2b_sub_97_p10 c4_B2b_sub_97_p11))))

private theorem c4_B2b_sub_98_p0 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41290517 41290517) (.lf 43761420 48368705)) (.spT (.lf 41262295 41262295) (.lf 43761420 48325969))) (.spT (.lf 41221308 41221308) (.lf 43740052 48283233))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_98_p1 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 41169125 41169125) (.lf 43718715 48219192)) (.spT (.lf 41119691 41119691) (.lf 43697379 48155182))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_98_p2 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41072937 41072937) (.lf 43676032 48091141)) (.spT (.lf 41028794 41028794) (.lf 43654716 48027194))) (.spC (.spT (.lf 40987197 40987197) (.lf 43633400 47984541)) (.spT (.lf 40948083 40948083) (.lf 43633400 47920625)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_98_p3 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40911392 40911392) (.lf 43612209 47878378)) (.spT (.lf 40877066 40877066) (.lf 43612209 47835788))) (.spC (.spT (.lf 40845049 40845049) (.lf 43612209 47793198)) (.spT (.lf 40815288 40815288) (.lf 43612209 47750608)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_98_p4 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40787731 40787731) (.lf 43590914 47708018)) (.spT (.lf 40762328 40762328) (.lf 43612209 47686723))) (.spC (.spT (.lf 40739033 40739033) (.lf 43612209 47644133)) (.spT (.lf 40717799 40717799) (.lf 43612209 47622838)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_98_p5 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40698581 40698581) (.lf 43612095 47580466)) (.spT (.lf 40681338 40681338) (.lf 43633400 47559161))) (.spC (.spT (.lf 40666028 40666028) (.lf 43633390 47537855)) (.spT (.lf 40652612 40652612) (.lf 43654705 47516539)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_98_p6 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40641051 40641051) (.lf 43676011 47495234)) (.spT (.lf 40631309 40631309) (.lf 43697337 47495234))) (.spC (.spT (.lf 40623351 40623351) (.lf 43697337 47473897)) (.spT (.lf 40617142 40617142) (.lf 43718684 47452550)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_98_p7 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40612650 40612650) (.lf 43739771 47452561)) (.spT (.lf 40609842 40609842) (.lf 43761139 47431193))) (.spC (.spT (.lf 40608689 40608689) (.lf 43803895 47431183)) (.spT (.lf 40609160 40609160) (.lf 43825284 47431183)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_98_p8 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40611227 40611227) (.lf 43846714 47431183)) (.spT (.lf 40614863 40614863) (.lf 43889554 47431183))) (.spC (.spT (.lf 40620040 40620040) (.lf 43910974 47431183)) (.spT (.lf 40626734 40626734) (.lf 43953877 47431183)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_98 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41290517 41290517) (.lf 43761420 48368705)) (.spT (.lf 41262295 41262295) (.lf 43761420 48325969))) (.spT (.lf 41221308 41221308) (.lf 43740052 48283233))) (.spC (.spT (.lf 41169125 41169125) (.lf 43718715 48219192)) (.spT (.lf 41119691 41119691) (.lf 43697379 48155182)))) (.spC (.spC (.spT (.lf 41072937 41072937) (.lf 43676032 48091141)) (.spT (.lf 41028794 41028794) (.lf 43654716 48027194))) (.spC (.spT (.lf 40987197 40987197) (.lf 43633400 47984541)) (.spT (.lf 40948083 40948083) (.lf 43633400 47920625))))) (.spC (.spC (.spC (.spT (.lf 40911392 40911392) (.lf 43612209 47878378)) (.spT (.lf 40877066 40877066) (.lf 43612209 47835788))) (.spC (.spT (.lf 40845049 40845049) (.lf 43612209 47793198)) (.spT (.lf 40815288 40815288) (.lf 43612209 47750608)))) (.spC (.spC (.spT (.lf 40787731 40787731) (.lf 43590914 47708018)) (.spT (.lf 40762328 40762328) (.lf 43612209 47686723))) (.spC (.spT (.lf 40739033 40739033) (.lf 43612209 47644133)) (.spT (.lf 40717799 40717799) (.lf 43612209 47622838)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40698581 40698581) (.lf 43612095 47580466)) (.spT (.lf 40681338 40681338) (.lf 43633400 47559161))) (.spC (.spT (.lf 40666028 40666028) (.lf 43633390 47537855)) (.spT (.lf 40652612 40652612) (.lf 43654705 47516539)))) (.spC (.spC (.spT (.lf 40641051 40641051) (.lf 43676011 47495234)) (.spT (.lf 40631309 40631309) (.lf 43697337 47495234))) (.spC (.spT (.lf 40623351 40623351) (.lf 43697337 47473897)) (.spT (.lf 40617142 40617142) (.lf 43718684 47452550))))) (.spC (.spC (.spC (.spT (.lf 40612650 40612650) (.lf 43739771 47452561)) (.spT (.lf 40609842 40609842) (.lf 43761139 47431193))) (.spC (.spT (.lf 40608689 40608689) (.lf 43803895 47431183)) (.spT (.lf 40609160 40609160) (.lf 43825284 47431183)))) (.spC (.spC (.spT (.lf 40611227 40611227) (.lf 43846714 47431183)) (.spT (.lf 40614863 40614863) (.lf 43889554 47431183))) (.spC (.spT (.lf 40620040 40620040) (.lf 43910974 47431183)) (.spT (.lf 40626734 40626734) (.lf 43953877 47431183))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) c4_B2b_sub_98_p0 c4_B2b_sub_98_p1) c4_B2b_sub_98_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B2b_sub_98_p3 c4_B2b_sub_98_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B2b_sub_98_p5 c4_B2b_sub_98_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B2b_sub_98_p7 c4_B2b_sub_98_p8)))

private theorem c4_B2b_sub_99_p0 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67838763 67838763) (.lf 73565901 81478850)) (.spT (.lf 67812540 67812540) (.lf 73637778 81406973))) (.spC (.spT (.lf 67800658 67800658) (.lf 73709725 81370965)) (.spT (.lf 67802431 67802431) (.lf 73817751 81334956)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_99_p1 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67817229 67817229) (.lf 73925919 81334780)) (.spT (.lf 67844470 67844470) (.lf 74034314 81334780))) (.spC (.spT (.lf 67883618 67883618) (.lf 74178966 81370965)) (.spT (.lf 67934180 67934180) (.lf 74323988 81370965)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_99_p2 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67995698 67995698) (.lf 74466549 81405528)) (.spT (.lf 68067749 68067749) (.lf 74612134 81478320))) (.spC (.spT (.lf 68149943 68149943) (.lf 74794293 81551326)) (.spT (.lf 68241918 68241918) (.lf 74977164 81624474)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_99_p3 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68343339 68343339) (.lf 75197547 81697555)) (.spT (.lf 68453894 68453894) (.lf 75381314 81807815))) (.spC (.spT (.lf 64970883 70400726) (.lf 75602483 81918292)) (.spT (.lf 65129736 70483474) (.lf 75787330 82029200)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_99 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 67838763 67838763) (.lf 73565901 81478850)) (.spT (.lf 67812540 67812540) (.lf 73637778 81406973))) (.spC (.spT (.lf 67800658 67800658) (.lf 73709725 81370965)) (.spT (.lf 67802431 67802431) (.lf 73817751 81334956)))) (.spC (.spC (.spT (.lf 67817229 67817229) (.lf 73925919 81334780)) (.spT (.lf 67844470 67844470) (.lf 74034314 81334780))) (.spC (.spT (.lf 67883618 67883618) (.lf 74178966 81370965)) (.spT (.lf 67934180 67934180) (.lf 74323988 81370965))))) (.spC (.spC (.spC (.spT (.lf 67995698 67995698) (.lf 74466549 81405528)) (.spT (.lf 68067749 68067749) (.lf 74612134 81478320))) (.spC (.spT (.lf 68149943 68149943) (.lf 74794293 81551326)) (.spT (.lf 68241918 68241918) (.lf 74977164 81624474)))) (.spC (.spC (.spT (.lf 68343339 68343339) (.lf 75197547 81697555)) (.spT (.lf 68453894 68453894) (.lf 75381314 81807815))) (.spC (.spT (.lf 64970883 70400726) (.lf 75602483 81918292)) (.spT (.lf 65129736 70483474) (.lf 75787330 82029200)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B2b_sub_99_p0 c4_B2b_sub_99_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B2b_sub_99_p2 c4_B2b_sub_99_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15294432 16673567) (.lf 17878423 19467071)) (.spT (.lf 15279481 16641345) (.lf 17860946 19432118))) (.spC (.lf 28147821 30653237) (.lf 28147821 30653237))) (.spT (.spC (.spT (.lf 15249639 16611068) (.lf 17826062 19396390)) (.spT (.lf 15227235 16580241) (.lf 17799872 19361471))) (.spC (.lf 28120360 30681488) (.lf 28120360 30681488)))) (.spC (.spT (.spC (.spT (.lf 15210160 16553166) (.lf 17779912 19331277)) (.spT (.lf 15187912 16453203) (.lf 17753906 19296602))) (.spC (.lf 28155184 30603211) (.lf 28127689 30589463))) (.spT (.spC (.spT (.lf 15173091 16428124) (.lf 17736581 19268748)) (.spT (.lf 15150875 16397658) (.lf 21436051 21436051))) (.spC (.lf 28113981 30550155) (.spT (.lf 26925622 26925622) (.lf 28100254 30550155)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15066936 16370013) (.lf 21411839 21411839)) (.spT (.lf 15044854 16339592) (.lf 21387970 21387970))) (.spC (.spT (.lf 26906676 26906676) (.lf 28086459 30513267)) (.spT (.lf 26888106 26888106) (.lf 28086459 30499559)))) (.spT (.spC (.spT (.lf 15030187 16320739) (.lf 21364441 21364441)) (.spT (.lf 15008138 16298993) (.lf 21341247 21341247))) (.spC (.spT (.lf 26869908 26869908) (.lf 28059044 30476536)) (.spT (.lf 26852078 26852078) (.lf 28059044 30462849))))) (.spC (.spT (.spC (.spT (.lf 14998096 16267441) (.lf 21318386 21318386)) (.spT (.lf 14968888 16238635) (.lf 21295853 21295853))) (.spC (.spT (.lf 26834611 26834611) (.lf 28052341 30433214)) (.spT (.lf 26817505 26817505) (.lf 28052341 30419503)))) (.spT (.spC (.spT (.lf 14954277 16219518) (.lf 21273645 21273645)) (.spT (.lf 14939688 16187997) (.lf 21251758 21251758))) (.spC (.spT (.lf 26800755 26800755) (.lf 28038657 30396806)) (.spT (.lf 26784359 26784359) (.lf 28024960 30369412))))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14925289 16095024) (.lf 21230190 21230190)) (.spT (.lf 14903437 16065019) (.lf 21208936 21208936))) (.spC (.spT (.lf 26768311 26768311) (.lf 28025318 30358170)) (.spT (.lf 26752609 26752609) (.lf 28011641 30344493)))) (.spT (.spC (.spT (.lf 14888890 16046052) (.lf 21187994 21187994)) (.spT (.lf 14874336 16023219) (.lf 21167360 21167360))) (.spC (.spT (.lf 26737250 26737250) (.lf 28011628 30321825)) (.spT (.lf 26722229 26722229) (.lf 27997963 30308161))))) (.spC (.spT (.spC (.spT (.lf 14859817 15995738) (.lf 21147031 21147031)) (.spT (.lf 14845277 15972928) (.lf 21127005 21127005))) (.spC (.spT (.lf 26707544 26707544) (.lf 27984286 30271851)) (.spT (.lf 26693190 26693190) (.lf 27984286 30271851)))) (.spT (.spC (.spT (.lf 14820520 15955149) (.lf 21107276 21107276)) (.spT (.lf 14806075 15924007) (.lf 21087844 21087844))) (.spC (.spT (.lf 26679166 26679166) (.lf 27977326 30253152)) (.spT (.lf 26665468 26665468) (.lf 27977326 30225804)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 14791634 15905015) (.lf 14791634 15905015)) (.lf 21068704 21068704)) (.spT (.lf 14709417 15882376) (.lf 21049855 21049855))) (.spC (.spT (.lf 26652092 26652092) (.lf 27963698 30216899)) (.spT (.lf 26639036 26639036) (.lf 27963698 30203238)))) (.spT (.spC (.spT (.lf 14695060 15854982) (.lf 21031292 21031292)) (.spT (.spC (.lf 14680709 15832365) (.lf 14680709 15832365)) (.lf 21013014 21013014))) (.spC (.spT (.lf 26626297 26626297) (.lf 27963698 30194343)) (.spT (.lf 26613871 26613871) (.lf 27950050 30167048))))) (.spC (.spT (.spC (.spT (.spC (.lf 14602393 15815348) (.lf 14602393 15815348)) (.lf 20995017 20995017)) (.spT (.spC (.lf 14581096 15785835) (.lf 14581096 15785835)) (.lf 20977298 20977298))) (.spC (.spT (.lf 26601756 26601756) (.lf 27950030 30155548)) (.spT (.lf 26589948 26589948) (.lf 27950030 30141914)))) (.spT (.spC (.spT (.spC (.lf 14577397 15770379) (.lf 14591633 15713436)) (.lf 20959856 20959856)) (.spT (.spC (.lf 14591577 15705129) (.lf 14563133 15747795)) (.lf 20942686 20942686))) (.spC (.spT (.lf 26578445 26578445) (.lf 27936383 30122183)) (.spT (.lf 26567245 26567245) (.lf 27936383 30122183))))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41290517 41290517) (.lf 43761420 48368705)) (.spT (.lf 41262295 41262295) (.lf 43761420 48325969))) (.spT (.lf 41221308 41221308) (.lf 43740052 48283233))) (.spC (.spT (.lf 41169125 41169125) (.lf 43718715 48219192)) (.spT (.lf 41119691 41119691) (.lf 43697379 48155182)))) (.spC (.spC (.spT (.lf 41072937 41072937) (.lf 43676032 48091141)) (.spT (.lf 41028794 41028794) (.lf 43654716 48027194))) (.spC (.spT (.lf 40987197 40987197) (.lf 43633400 47984541)) (.spT (.lf 40948083 40948083) (.lf 43633400 47920625))))) (.spC (.spC (.spC (.spT (.lf 40911392 40911392) (.lf 43612209 47878378)) (.spT (.lf 40877066 40877066) (.lf 43612209 47835788))) (.spC (.spT (.lf 40845049 40845049) (.lf 43612209 47793198)) (.spT (.lf 40815288 40815288) (.lf 43612209 47750608)))) (.spC (.spC (.spT (.lf 40787731 40787731) (.lf 43590914 47708018)) (.spT (.lf 40762328 40762328) (.lf 43612209 47686723))) (.spC (.spT (.lf 40739033 40739033) (.lf 43612209 47644133)) (.spT (.lf 40717799 40717799) (.lf 43612209 47622838)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40698581 40698581) (.lf 43612095 47580466)) (.spT (.lf 40681338 40681338) (.lf 43633400 47559161))) (.spC (.spT (.lf 40666028 40666028) (.lf 43633390 47537855)) (.spT (.lf 40652612 40652612) (.lf 43654705 47516539)))) (.spC (.spC (.spT (.lf 40641051 40641051) (.lf 43676011 47495234)) (.spT (.lf 40631309 40631309) (.lf 43697337 47495234))) (.spC (.spT (.lf 40623351 40623351) (.lf 43697337 47473897)) (.spT (.lf 40617142 40617142) (.lf 43718684 47452550))))) (.spC (.spC (.spC (.spT (.lf 40612650 40612650) (.lf 43739771 47452561)) (.spT (.lf 40609842 40609842) (.lf 43761139 47431193))) (.spC (.spT (.lf 40608689 40608689) (.lf 43803895 47431183)) (.spT (.lf 40609160 40609160) (.lf 43825284 47431183)))) (.spC (.spC (.spT (.lf 40611227 40611227) (.lf 43846714 47431183)) (.spT (.lf 40614863 40614863) (.lf 43889554 47431183))) (.spC (.spT (.lf 40620040 40620040) (.lf 43910974 47431183)) (.spT (.lf 40626734 40626734) (.lf 43953877 47431183))))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 67838763 67838763) (.lf 73565901 81478850)) (.spT (.lf 67812540 67812540) (.lf 73637778 81406973))) (.spC (.spT (.lf 67800658 67800658) (.lf 73709725 81370965)) (.spT (.lf 67802431 67802431) (.lf 73817751 81334956)))) (.spC (.spC (.spT (.lf 67817229 67817229) (.lf 73925919 81334780)) (.spT (.lf 67844470 67844470) (.lf 74034314 81334780))) (.spC (.spT (.lf 67883618 67883618) (.lf 74178966 81370965)) (.spT (.lf 67934180 67934180) (.lf 74323988 81370965))))) (.spC (.spC (.spC (.spT (.lf 67995698 67995698) (.lf 74466549 81405528)) (.spT (.lf 68067749 68067749) (.lf 74612134 81478320))) (.spC (.spT (.lf 68149943 68149943) (.lf 74794293 81551326)) (.spT (.lf 68241918 68241918) (.lf 74977164 81624474)))) (.spC (.spC (.spT (.lf 68343339 68343339) (.lf 75197547 81697555)) (.spT (.lf 68453894 68453894) (.lf 75381314 81807815))) (.spC (.spT (.lf 64970883 70400726) (.lf 75602483 81918292)) (.spT (.lf 65129736 70483474) (.lf 75787330 82029200)))))) = true) :=
  ⟨c4_B2b_sub_96, c4_B2b_sub_97, c4_B2b_sub_98, c4_B2b_sub_99⟩
