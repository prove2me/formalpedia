-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P03_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:27:26.724694+00:00
-- url     : https://prove2.me/submissions/ed170e0c-8ab5-49aa-8be0-3fa35fcf6297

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
import Definitions.hex_b6.hex_bf.Def_YuHalf_Cert_Data_C4_B11_Base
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

private theorem c4_B11_sub_102_p0 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16080645 17560907) (.lf 18627354 20398668)) (.spT (.lf 16080645 17542752) (.lf 18627354 20380512))) (.lf 29002027 31702893)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_102_p1 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16015683 17522124) (.lf 18636431 20361268)) (.spT (.lf 16007882 17496274) (.lf 18627354 20334035))) (.lf 28909072 31563460)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_102_p2 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16072797 17478653) (.lf 18618263 20315029)) (.spT (.lf 16015664 17457742) (.lf 18636409 20296882))) (.lf 28894963 31502681)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_102_p3 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16074442 17440527) (.lf 18620168 20277194)) (.spT (.lf 16074442 17476788) (.lf 18620168 20240719))) (.lf 28894963 31444613)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_102_p4 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16074438 17466770) (.lf 18620164 20230700)) (.spT (.lf 16074438 17448533) (.lf 18620164 20212463))) (.lf 28894956 31398117)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_102_p5 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16074461 17420569) (.lf 18620190 20184504)) (.spT (.lf 16009558 17337331) (.lf 18629304 20175389))) (.lf 28880854 31337356)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_102_p6 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16066593 17384604) (.lf 18611076 20147186)) (.spT (.lf 16066593 17366376) (.lf 18611076 20128957))) (.lf 28880854 31290923)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_102_p7 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16073717 17343522) (.lf 18619329 20107328)) (.spT (.lf 16073717 17325339) (.lf 18619329 20089145))) (.lf 28880854 31232883)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_102_p8 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16073710 17306451) (.lf 18619320 20070256)) (.spT (.lf 16073710 17288268) (.lf 18619320 20052073))) (.lf 28927272 31186714)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_102_p9 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16073710 17270085) (.lf 18619320 20033890)) (.spT (.lf 16073710 17251902) (.lf 18619320 20015707))) (.lf 28927272 31093850)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_102_p10 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16073702 17232805) (.lf 18619311 19996609)) (.spT (.lf 16073702 17214622) (.lf 18619311 19978426))) (.lf 28927259 31047472)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_102_p11 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16073702 17192747) (.lf 18619311 19956551)) (.spT (.lf 16073702 17174555) (.lf 18619311 19938359))) (.lf 28894935 30957261)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_102_p12 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16066593 17151025) (.lf 18611076 19913607)) (.spT (.lf 16066593 17132797) (.lf 18611076 19895379))) (.lf 28880854 30908073)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_102_p13 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16074438 17118788) (.lf 18620164 19882719)) (.spT (.lf 16001703 17100551) (.lf 18620164 19864482))) (.lf 28894956 30864316)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_102_p14 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16074442 17090563) (.lf 18620168 19854494)) (.spT (.lf 16074442 17072326) (.lf 18620168 19836257))) (.lf 28894963 30817856)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_102_p15 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16007867 17052117) (.lf 18627336 19817112)) (.spT (.lf 16000069 17026244) (.lf 18618263 19789893))) (.lf 28894963 30771401)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_102 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16080645 17560907) (.lf 18627354 20398668)) (.spT (.lf 16080645 17542752) (.lf 18627354 20380512))) (.lf 29002027 31702893)) (.spT (.spC (.spT (.lf 16015683 17522124) (.lf 18636431 20361268)) (.spT (.lf 16007882 17496274) (.lf 18627354 20334035))) (.lf 28909072 31563460))) (.spC (.spT (.spC (.spT (.lf 16072797 17478653) (.lf 18618263 20315029)) (.spT (.lf 16015664 17457742) (.lf 18636409 20296882))) (.lf 28894963 31502681)) (.spT (.spC (.spT (.lf 16074442 17440527) (.lf 18620168 20277194)) (.spT (.lf 16074442 17476788) (.lf 18620168 20240719))) (.lf 28894963 31444613)))) (.spC (.spC (.spT (.spC (.spT (.lf 16074438 17466770) (.lf 18620164 20230700)) (.spT (.lf 16074438 17448533) (.lf 18620164 20212463))) (.lf 28894956 31398117)) (.spT (.spC (.spT (.lf 16074461 17420569) (.lf 18620190 20184504)) (.spT (.lf 16009558 17337331) (.lf 18629304 20175389))) (.lf 28880854 31337356))) (.spC (.spT (.spC (.spT (.lf 16066593 17384604) (.lf 18611076 20147186)) (.spT (.lf 16066593 17366376) (.lf 18611076 20128957))) (.lf 28880854 31290923)) (.spT (.spC (.spT (.lf 16073717 17343522) (.lf 18619329 20107328)) (.spT (.lf 16073717 17325339) (.lf 18619329 20089145))) (.lf 28880854 31232883))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16073710 17306451) (.lf 18619320 20070256)) (.spT (.lf 16073710 17288268) (.lf 18619320 20052073))) (.lf 28927272 31186714)) (.spT (.spC (.spT (.lf 16073710 17270085) (.lf 18619320 20033890)) (.spT (.lf 16073710 17251902) (.lf 18619320 20015707))) (.lf 28927272 31093850))) (.spC (.spT (.spC (.spT (.lf 16073702 17232805) (.lf 18619311 19996609)) (.spT (.lf 16073702 17214622) (.lf 18619311 19978426))) (.lf 28927259 31047472)) (.spT (.spC (.spT (.lf 16073702 17192747) (.lf 18619311 19956551)) (.spT (.lf 16073702 17174555) (.lf 18619311 19938359))) (.lf 28894935 30957261)))) (.spC (.spC (.spT (.spC (.spT (.lf 16066593 17151025) (.lf 18611076 19913607)) (.spT (.lf 16066593 17132797) (.lf 18611076 19895379))) (.lf 28880854 30908073)) (.spT (.spC (.spT (.lf 16074438 17118788) (.lf 18620164 19882719)) (.spT (.lf 16001703 17100551) (.lf 18620164 19864482))) (.lf 28894956 30864316))) (.spC (.spT (.spC (.spT (.lf 16074442 17090563) (.lf 18620168 19854494)) (.spT (.lf 16074442 17072326) (.lf 18620168 19836257))) (.lf 28894963 30817856)) (.spT (.spC (.spT (.lf 16007867 17052117) (.lf 18627336 19817112)) (.spT (.lf 16000069 17026244) (.lf 18618263 19789893))) (.lf 28894963 30771401)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩) (by decide +kernel) c4_B11_sub_102_p0 c4_B11_sub_102_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩) (by decide +kernel) c4_B11_sub_102_p2 c4_B11_sub_102_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩) (by decide +kernel) c4_B11_sub_102_p4 c4_B11_sub_102_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩) (by decide +kernel) c4_B11_sub_102_p6 c4_B11_sub_102_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩) (by decide +kernel) c4_B11_sub_102_p8 c4_B11_sub_102_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩) (by decide +kernel) c4_B11_sub_102_p10 c4_B11_sub_102_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩) (by decide +kernel) c4_B11_sub_102_p12 c4_B11_sub_102_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩) (by decide +kernel) c4_B11_sub_102_p14 c4_B11_sub_102_p15))))

private theorem c4_B11_sub_103_p0 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16017010 17015351) (.lf 18637975 19781926)) (.spT (.lf 16009174 16998468) (.lf 18628857 19763689))) (.lf 28987204 30726798)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_103_p1 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16009155 16985808) (.lf 18628834 19751026)) (.spT (.lf 16009155 16967563) (.lf 18628834 19732780))) (.lf 28908412 30682999)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_103_p2 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16024835 16948242) (.lf 18647080 19716168)) (.spT (.lf 16024835 16929997) (.lf 18647080 19697923))) (.lf 29001365 30648142)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_103_p3 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16015333 16918729) (.lf 18636023 19685014)) (.spT (.lf 16015333 16900566) (.lf 18636023 19666850))) (.lf 29015526 30604343)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_103_p4 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16016979 16946666) (.lf 18637939 19640431)) (.spT (.lf 16032667 16934900) (.lf 18656194 19631303))) (.lf 29015539 30557767)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_103_p5 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16097644 16926069) (.lf 18647044 19621150)) (.spT (.lf 16097644 16907806) (.lf 18647044 19602886))) (.lf 28936670 30432512)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_103_p6 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16032628 16887229) (.lf 18656149 19583626)) (.spT (.lf 16032628 16868957) (.lf 18656149 19565353))) (.lf 28950799 30400267)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_103_p7 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16032628 16858957) (.lf 18656149 19555353)) (.spT (.lf 16048331 16838043) (.lf 18674422 19537081))) (.lf 28950799 30353722)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_103_p8 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16046616 16828126) (.lf 18672426 19526875)) (.spT (.lf 16054433 16817716) (.lf 18681522 19517780))) (.lf 28964908 30321411)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_103_p9 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16046632 16799664) (.lf 18672444 19498416)) (.spT (.lf 16127426 16780150) (.lf 18681544 19480216))) (.lf 28979051 30289123)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_103_p10 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16128369 16760668) (.lf 18682636 19460893)) (.spT (.lf 16063233 16750222) (.lf 18691763 19451766))) (.lf 29086433 30256826)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_103_p11 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16099737 16731869) (.lf 18691758 19433413)) (.spT (.lf 16071077 16721418) (.lf 18700889 19424281))) (.lf 29100636 30224507)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_103_p12 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16071077 16702085) (.lf 18700889 19404948)) (.spT (.lf 16078928 16691629) (.lf 18710025 19395813))) (.lf 29021535 30098862)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_103_p13 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16078924 16681428) (.lf 18710021 19385610)) (.spT (.lf 16086779 16661826) (.lf 18719161 19367330))) (.lf 29035706 30066465)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_103_p14 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16124067 16679813) (.lf 18720005 19348877)) (.spT (.lf 16124067 16643251) (.lf 18720005 19348877))) (.lf 29049890 30034059)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_103_p15 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16131940 16659208) (.lf 18729145 19329575)) (.spT (.lf 16131940 16640865) (.lf 18729145 19311231))) (.lf 29064075 30001631)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_103 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16017010 17015351) (.lf 18637975 19781926)) (.spT (.lf 16009174 16998468) (.lf 18628857 19763689))) (.lf 28987204 30726798)) (.spT (.spC (.spT (.lf 16009155 16985808) (.lf 18628834 19751026)) (.spT (.lf 16009155 16967563) (.lf 18628834 19732780))) (.lf 28908412 30682999))) (.spC (.spT (.spC (.spT (.lf 16024835 16948242) (.lf 18647080 19716168)) (.spT (.lf 16024835 16929997) (.lf 18647080 19697923))) (.lf 29001365 30648142)) (.spT (.spC (.spT (.lf 16015333 16918729) (.lf 18636023 19685014)) (.spT (.lf 16015333 16900566) (.lf 18636023 19666850))) (.lf 29015526 30604343)))) (.spC (.spC (.spT (.spC (.spT (.lf 16016979 16946666) (.lf 18637939 19640431)) (.spT (.lf 16032667 16934900) (.lf 18656194 19631303))) (.lf 29015539 30557767)) (.spT (.spC (.spT (.lf 16097644 16926069) (.lf 18647044 19621150)) (.spT (.lf 16097644 16907806) (.lf 18647044 19602886))) (.lf 28936670 30432512))) (.spC (.spT (.spC (.spT (.lf 16032628 16887229) (.lf 18656149 19583626)) (.spT (.lf 16032628 16868957) (.lf 18656149 19565353))) (.lf 28950799 30400267)) (.spT (.spC (.spT (.lf 16032628 16858957) (.lf 18656149 19555353)) (.spT (.lf 16048331 16838043) (.lf 18674422 19537081))) (.lf 28950799 30353722))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16046616 16828126) (.lf 18672426 19526875)) (.spT (.lf 16054433 16817716) (.lf 18681522 19517780))) (.lf 28964908 30321411)) (.spT (.spC (.spT (.lf 16046632 16799664) (.lf 18672444 19498416)) (.spT (.lf 16127426 16780150) (.lf 18681544 19480216))) (.lf 28979051 30289123))) (.spC (.spT (.spC (.spT (.lf 16128369 16760668) (.lf 18682636 19460893)) (.spT (.lf 16063233 16750222) (.lf 18691763 19451766))) (.lf 29086433 30256826)) (.spT (.spC (.spT (.lf 16099737 16731869) (.lf 18691758 19433413)) (.spT (.lf 16071077 16721418) (.lf 18700889 19424281))) (.lf 29100636 30224507)))) (.spC (.spC (.spT (.spC (.spT (.lf 16071077 16702085) (.lf 18700889 19404948)) (.spT (.lf 16078928 16691629) (.lf 18710025 19395813))) (.lf 29021535 30098862)) (.spT (.spC (.spT (.lf 16078924 16681428) (.lf 18710021 19385610)) (.spT (.lf 16086779 16661826) (.lf 18719161 19367330))) (.lf 29035706 30066465))) (.spC (.spT (.spC (.spT (.lf 16124067 16679813) (.lf 18720005 19348877)) (.spT (.lf 16124067 16643251) (.lf 18720005 19348877))) (.lf 29049890 30034059)) (.spT (.spC (.spT (.lf 16131940 16659208) (.lf 18729145 19329575)) (.spT (.lf 16131940 16640865) (.lf 18729145 19311231))) (.lf 29064075 30001631)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩) (by decide +kernel) c4_B11_sub_103_p0 c4_B11_sub_103_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩) (by decide +kernel) c4_B11_sub_103_p2 c4_B11_sub_103_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩) (by decide +kernel) c4_B11_sub_103_p4 c4_B11_sub_103_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩) (by decide +kernel) c4_B11_sub_103_p6 c4_B11_sub_103_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩) (by decide +kernel) c4_B11_sub_103_p8 c4_B11_sub_103_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩) (by decide +kernel) c4_B11_sub_103_p10 c4_B11_sub_103_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩) (by decide +kernel) c4_B11_sub_103_p12 c4_B11_sub_103_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩) (by decide +kernel) c4_B11_sub_103_p14 c4_B11_sub_103_p15))))

private theorem c4_B11_sub_104_p0 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16139556 16638860) (.lf 18737988 19310487)) (.spT (.lf 16139556 16620507) (.lf 18737988 19292134))) (.lf 29077797 29969229)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_104_p1 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16153653 16607997) (.lf 18754354 19281958)) (.spT (.lf 16161521 16597560) (.lf 18763489 19272823))) (.lf 29091995 29936770)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_104_p2 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16155329 16572570) (.lf 18756300 19246808)) (.spT (.lf 16163240 16562075) (.lf 18765485 19237623))) (.lf 29199803 29915967)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_104_p3 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16177319 16549499) (.lf 18781831 19227377)) (.spT (.lf 16177319 16567894) (.lf 18781831 19209089))) (.lf 29214068 29883460)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_104_p4 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16177357 16527460) (.lf 18781875 19205345)) (.spT (.lf 16177357 16545837) (.lf 18781875 19187039))) (.lf 29242611 29853533)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_104_p5 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16194091 16536465) (.lf 18801303 19180398)) (.spT (.lf 16194091 16527285) (.lf 18801303 19171218))) (.lf 29210004 29785824)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_104_p6 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16201994 16515754) (.lf 18810478 19160978)) (.spT (.lf 16209909 16505272) (.lf 18819668 19151788))) (.lf 29238536 29767573)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_104_p7 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16217824 16493769) (.lf 18828857 19141577)) (.spT (.lf 16217824 16475381) (.lf 18828857 19123189))) (.lf 29252813 29734964)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_104_p8 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16225809 16463622) (.lf 18838127 19112733)) (.spT (.lf 16233736 16453125) (.lf 18847330 19103531))) (.lf 29281513 29716514)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_104_p9 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16241662 16442600) (.lf 18856533 19094300)) (.spT (.lf 16249593 16432098) (.lf 18865740 19085093))) (.lf 29295811 29636833)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_104_p10 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16249593 16421844) (.lf 18865740 19074839)) (.spT (.lf 16257531 16411331) (.lf 18874957 19065622))) (.lf 29324434 29618455)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_104_p11 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16265469 16418221) (.lf 18884173 19055367)) (.spT (.lf 16273415 16407708) (.lf 18893398 19046141))) (.lf 29353085 29600060)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_104_p12 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16281295 16398857) (.lf 18902547 19038568)) (.spT (.lf 16281295 16380398) (.lf 18902547 19020109))) (.lf 29367299 29579137)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_104_p13 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16289253 16387300) (.lf 18911786 19009833)) (.spT (.lf 16297211 16376780) (.lf 18921024 19000594))) (.lf 29396006 29513521)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_104_p14 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16305172 16366209) (.lf 18930268 18991305)) (.spT (.lf 16313137 16355679) (.lf 18939516 18982057))) (.lf 29424734 29495019)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_104_p15 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16321103 16344134) (.lf 18948763 18971795)) (.spT (.lf 16329076 16342850) (.lf 18958020 18971795))) (.lf 29453483 29476514)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_104 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16139556 16638860) (.lf 18737988 19310487)) (.spT (.lf 16139556 16620507) (.lf 18737988 19292134))) (.lf 29077797 29969229)) (.spT (.spC (.spT (.lf 16153653 16607997) (.lf 18754354 19281958)) (.spT (.lf 16161521 16597560) (.lf 18763489 19272823))) (.lf 29091995 29936770))) (.spC (.spT (.spC (.spT (.lf 16155329 16572570) (.lf 18756300 19246808)) (.spT (.lf 16163240 16562075) (.lf 18765485 19237623))) (.lf 29199803 29915967)) (.spT (.spC (.spT (.lf 16177319 16549499) (.lf 18781831 19227377)) (.spT (.lf 16177319 16567894) (.lf 18781831 19209089))) (.lf 29214068 29883460)))) (.spC (.spC (.spT (.spC (.spT (.lf 16177357 16527460) (.lf 18781875 19205345)) (.spT (.lf 16177357 16545837) (.lf 18781875 19187039))) (.lf 29242611 29853533)) (.spT (.spC (.spT (.lf 16194091 16536465) (.lf 18801303 19180398)) (.spT (.lf 16194091 16527285) (.lf 18801303 19171218))) (.lf 29210004 29785824))) (.spC (.spT (.spC (.spT (.lf 16201994 16515754) (.lf 18810478 19160978)) (.spT (.lf 16209909 16505272) (.lf 18819668 19151788))) (.lf 29238536 29767573)) (.spT (.spC (.spT (.lf 16217824 16493769) (.lf 18828857 19141577)) (.spT (.lf 16217824 16475381) (.lf 18828857 19123189))) (.lf 29252813 29734964))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16225809 16463622) (.lf 18838127 19112733)) (.spT (.lf 16233736 16453125) (.lf 18847330 19103531))) (.lf 29281513 29716514)) (.spT (.spC (.spT (.lf 16241662 16442600) (.lf 18856533 19094300)) (.spT (.lf 16249593 16432098) (.lf 18865740 19085093))) (.lf 29295811 29636833))) (.spC (.spT (.spC (.spT (.lf 16249593 16421844) (.lf 18865740 19074839)) (.spT (.lf 16257531 16411331) (.lf 18874957 19065622))) (.lf 29324434 29618455)) (.spT (.spC (.spT (.lf 16265469 16418221) (.lf 18884173 19055367)) (.spT (.lf 16273415 16407708) (.lf 18893398 19046141))) (.lf 29353085 29600060)))) (.spC (.spC (.spT (.spC (.spT (.lf 16281295 16398857) (.lf 18902547 19038568)) (.spT (.lf 16281295 16380398) (.lf 18902547 19020109))) (.lf 29367299 29579137)) (.spT (.spC (.spT (.lf 16289253 16387300) (.lf 18911786 19009833)) (.spT (.lf 16297211 16376780) (.lf 18921024 19000594))) (.lf 29396006 29513521))) (.spC (.spT (.spC (.spT (.lf 16305172 16366209) (.lf 18930268 18991305)) (.spT (.lf 16313137 16355679) (.lf 18939516 18982057))) (.lf 29424734 29495019)) (.spT (.spC (.spT (.lf 16321103 16344134) (.lf 18948763 18971795)) (.spT (.lf 16329076 16342850) (.lf 18958020 18971795))) (.lf 29453483 29476514)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩) (by decide +kernel) c4_B11_sub_104_p0 c4_B11_sub_104_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩) (by decide +kernel) c4_B11_sub_104_p2 c4_B11_sub_104_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩) (by decide +kernel) c4_B11_sub_104_p4 c4_B11_sub_104_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩) (by decide +kernel) c4_B11_sub_104_p6 c4_B11_sub_104_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩) (by decide +kernel) c4_B11_sub_104_p8 c4_B11_sub_104_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩) (by decide +kernel) c4_B11_sub_104_p10 c4_B11_sub_104_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩) (by decide +kernel) c4_B11_sub_104_p12 c4_B11_sub_104_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩) (by decide +kernel) c4_B11_sub_104_p14 c4_B11_sub_104_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16080645 17560907) (.lf 18627354 20398668)) (.spT (.lf 16080645 17542752) (.lf 18627354 20380512))) (.lf 29002027 31702893)) (.spT (.spC (.spT (.lf 16015683 17522124) (.lf 18636431 20361268)) (.spT (.lf 16007882 17496274) (.lf 18627354 20334035))) (.lf 28909072 31563460))) (.spC (.spT (.spC (.spT (.lf 16072797 17478653) (.lf 18618263 20315029)) (.spT (.lf 16015664 17457742) (.lf 18636409 20296882))) (.lf 28894963 31502681)) (.spT (.spC (.spT (.lf 16074442 17440527) (.lf 18620168 20277194)) (.spT (.lf 16074442 17476788) (.lf 18620168 20240719))) (.lf 28894963 31444613)))) (.spC (.spC (.spT (.spC (.spT (.lf 16074438 17466770) (.lf 18620164 20230700)) (.spT (.lf 16074438 17448533) (.lf 18620164 20212463))) (.lf 28894956 31398117)) (.spT (.spC (.spT (.lf 16074461 17420569) (.lf 18620190 20184504)) (.spT (.lf 16009558 17337331) (.lf 18629304 20175389))) (.lf 28880854 31337356))) (.spC (.spT (.spC (.spT (.lf 16066593 17384604) (.lf 18611076 20147186)) (.spT (.lf 16066593 17366376) (.lf 18611076 20128957))) (.lf 28880854 31290923)) (.spT (.spC (.spT (.lf 16073717 17343522) (.lf 18619329 20107328)) (.spT (.lf 16073717 17325339) (.lf 18619329 20089145))) (.lf 28880854 31232883))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16073710 17306451) (.lf 18619320 20070256)) (.spT (.lf 16073710 17288268) (.lf 18619320 20052073))) (.lf 28927272 31186714)) (.spT (.spC (.spT (.lf 16073710 17270085) (.lf 18619320 20033890)) (.spT (.lf 16073710 17251902) (.lf 18619320 20015707))) (.lf 28927272 31093850))) (.spC (.spT (.spC (.spT (.lf 16073702 17232805) (.lf 18619311 19996609)) (.spT (.lf 16073702 17214622) (.lf 18619311 19978426))) (.lf 28927259 31047472)) (.spT (.spC (.spT (.lf 16073702 17192747) (.lf 18619311 19956551)) (.spT (.lf 16073702 17174555) (.lf 18619311 19938359))) (.lf 28894935 30957261)))) (.spC (.spC (.spT (.spC (.spT (.lf 16066593 17151025) (.lf 18611076 19913607)) (.spT (.lf 16066593 17132797) (.lf 18611076 19895379))) (.lf 28880854 30908073)) (.spT (.spC (.spT (.lf 16074438 17118788) (.lf 18620164 19882719)) (.spT (.lf 16001703 17100551) (.lf 18620164 19864482))) (.lf 28894956 30864316))) (.spC (.spT (.spC (.spT (.lf 16074442 17090563) (.lf 18620168 19854494)) (.spT (.lf 16074442 17072326) (.lf 18620168 19836257))) (.lf 28894963 30817856)) (.spT (.spC (.spT (.lf 16007867 17052117) (.lf 18627336 19817112)) (.spT (.lf 16000069 17026244) (.lf 18618263 19789893))) (.lf 28894963 30771401)))))) = true) ∧
    (evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16017010 17015351) (.lf 18637975 19781926)) (.spT (.lf 16009174 16998468) (.lf 18628857 19763689))) (.lf 28987204 30726798)) (.spT (.spC (.spT (.lf 16009155 16985808) (.lf 18628834 19751026)) (.spT (.lf 16009155 16967563) (.lf 18628834 19732780))) (.lf 28908412 30682999))) (.spC (.spT (.spC (.spT (.lf 16024835 16948242) (.lf 18647080 19716168)) (.spT (.lf 16024835 16929997) (.lf 18647080 19697923))) (.lf 29001365 30648142)) (.spT (.spC (.spT (.lf 16015333 16918729) (.lf 18636023 19685014)) (.spT (.lf 16015333 16900566) (.lf 18636023 19666850))) (.lf 29015526 30604343)))) (.spC (.spC (.spT (.spC (.spT (.lf 16016979 16946666) (.lf 18637939 19640431)) (.spT (.lf 16032667 16934900) (.lf 18656194 19631303))) (.lf 29015539 30557767)) (.spT (.spC (.spT (.lf 16097644 16926069) (.lf 18647044 19621150)) (.spT (.lf 16097644 16907806) (.lf 18647044 19602886))) (.lf 28936670 30432512))) (.spC (.spT (.spC (.spT (.lf 16032628 16887229) (.lf 18656149 19583626)) (.spT (.lf 16032628 16868957) (.lf 18656149 19565353))) (.lf 28950799 30400267)) (.spT (.spC (.spT (.lf 16032628 16858957) (.lf 18656149 19555353)) (.spT (.lf 16048331 16838043) (.lf 18674422 19537081))) (.lf 28950799 30353722))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16046616 16828126) (.lf 18672426 19526875)) (.spT (.lf 16054433 16817716) (.lf 18681522 19517780))) (.lf 28964908 30321411)) (.spT (.spC (.spT (.lf 16046632 16799664) (.lf 18672444 19498416)) (.spT (.lf 16127426 16780150) (.lf 18681544 19480216))) (.lf 28979051 30289123))) (.spC (.spT (.spC (.spT (.lf 16128369 16760668) (.lf 18682636 19460893)) (.spT (.lf 16063233 16750222) (.lf 18691763 19451766))) (.lf 29086433 30256826)) (.spT (.spC (.spT (.lf 16099737 16731869) (.lf 18691758 19433413)) (.spT (.lf 16071077 16721418) (.lf 18700889 19424281))) (.lf 29100636 30224507)))) (.spC (.spC (.spT (.spC (.spT (.lf 16071077 16702085) (.lf 18700889 19404948)) (.spT (.lf 16078928 16691629) (.lf 18710025 19395813))) (.lf 29021535 30098862)) (.spT (.spC (.spT (.lf 16078924 16681428) (.lf 18710021 19385610)) (.spT (.lf 16086779 16661826) (.lf 18719161 19367330))) (.lf 29035706 30066465))) (.spC (.spT (.spC (.spT (.lf 16124067 16679813) (.lf 18720005 19348877)) (.spT (.lf 16124067 16643251) (.lf 18720005 19348877))) (.lf 29049890 30034059)) (.spT (.spC (.spT (.lf 16131940 16659208) (.lf 18729145 19329575)) (.spT (.lf 16131940 16640865) (.lf 18729145 19311231))) (.lf 29064075 30001631)))))) = true) ∧
    (evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16139556 16638860) (.lf 18737988 19310487)) (.spT (.lf 16139556 16620507) (.lf 18737988 19292134))) (.lf 29077797 29969229)) (.spT (.spC (.spT (.lf 16153653 16607997) (.lf 18754354 19281958)) (.spT (.lf 16161521 16597560) (.lf 18763489 19272823))) (.lf 29091995 29936770))) (.spC (.spT (.spC (.spT (.lf 16155329 16572570) (.lf 18756300 19246808)) (.spT (.lf 16163240 16562075) (.lf 18765485 19237623))) (.lf 29199803 29915967)) (.spT (.spC (.spT (.lf 16177319 16549499) (.lf 18781831 19227377)) (.spT (.lf 16177319 16567894) (.lf 18781831 19209089))) (.lf 29214068 29883460)))) (.spC (.spC (.spT (.spC (.spT (.lf 16177357 16527460) (.lf 18781875 19205345)) (.spT (.lf 16177357 16545837) (.lf 18781875 19187039))) (.lf 29242611 29853533)) (.spT (.spC (.spT (.lf 16194091 16536465) (.lf 18801303 19180398)) (.spT (.lf 16194091 16527285) (.lf 18801303 19171218))) (.lf 29210004 29785824))) (.spC (.spT (.spC (.spT (.lf 16201994 16515754) (.lf 18810478 19160978)) (.spT (.lf 16209909 16505272) (.lf 18819668 19151788))) (.lf 29238536 29767573)) (.spT (.spC (.spT (.lf 16217824 16493769) (.lf 18828857 19141577)) (.spT (.lf 16217824 16475381) (.lf 18828857 19123189))) (.lf 29252813 29734964))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16225809 16463622) (.lf 18838127 19112733)) (.spT (.lf 16233736 16453125) (.lf 18847330 19103531))) (.lf 29281513 29716514)) (.spT (.spC (.spT (.lf 16241662 16442600) (.lf 18856533 19094300)) (.spT (.lf 16249593 16432098) (.lf 18865740 19085093))) (.lf 29295811 29636833))) (.spC (.spT (.spC (.spT (.lf 16249593 16421844) (.lf 18865740 19074839)) (.spT (.lf 16257531 16411331) (.lf 18874957 19065622))) (.lf 29324434 29618455)) (.spT (.spC (.spT (.lf 16265469 16418221) (.lf 18884173 19055367)) (.spT (.lf 16273415 16407708) (.lf 18893398 19046141))) (.lf 29353085 29600060)))) (.spC (.spC (.spT (.spC (.spT (.lf 16281295 16398857) (.lf 18902547 19038568)) (.spT (.lf 16281295 16380398) (.lf 18902547 19020109))) (.lf 29367299 29579137)) (.spT (.spC (.spT (.lf 16289253 16387300) (.lf 18911786 19009833)) (.spT (.lf 16297211 16376780) (.lf 18921024 19000594))) (.lf 29396006 29513521))) (.spC (.spT (.spC (.spT (.lf 16305172 16366209) (.lf 18930268 18991305)) (.spT (.lf 16313137 16355679) (.lf 18939516 18982057))) (.lf 29424734 29495019)) (.spT (.spC (.spT (.lf 16321103 16344134) (.lf 18948763 18971795)) (.spT (.lf 16329076 16342850) (.lf 18958020 18971795))) (.lf 29453483 29476514)))))) = true) :=
  ⟨c4_B11_sub_102, c4_B11_sub_103, c4_B11_sub_104⟩
