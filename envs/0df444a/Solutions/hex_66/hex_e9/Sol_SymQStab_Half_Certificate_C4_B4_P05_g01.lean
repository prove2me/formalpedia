-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P05_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:11:26.518499+00:00
-- url     : https://prove2.me/submissions/5a49dbd9-dba9-4e10-8007-7b005d2969d8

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_114_p0 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17922804 17922804) (.lf 19898451 20438436)) (.spT (.lf 17915930 17915930) (.lf 19888759 20419051))) (.lf 30866733 31752930)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_114_p1 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17909172 17909172) (.lf 19898427 20423371)) (.spT (.lf 17902528 17902528) (.lf 19888740 20403996))) (.lf 30950870 31712968)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_114_p2 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17895999 17895999) (.lf 19890846 20401442)) (.spT (.lf 17889584 17889584) (.lf 19881115 20381980))) (.lf 30935765 31685432)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_114_p3 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17883283 17883283) (.lf 19888716 20376557)) (.spT (.lf 17877096 17877096) (.lf 19879033 20357191))) (.lf 30935765 31660644)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_114_p4 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17871022 17871022) (.lf 19878995 20342085)) (.spT (.lf 17865061 17865061) (.lf 19878995 20342085))) (.lf 30920645 31620657)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_114_p5 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17859213 17859213) (.lf 19859639 20317309)) (.spT (.lf 17853478 17853478) (.lf 19859639 20317309))) (.lf 30920645 31595881)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_114_p6 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17847855 17847855) (.lf 19859639 20302229)) (.spT (.lf 17842345 17842345) (.lf 19859639 20292551))) (.lf 30920645 31571123)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_114_p7 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17836946 17836946) (.lf 19869294 20289881)) (.spT (.lf 17831659 17831659) (.lf 19849947 20270534))) (.lf 30856026 31494074)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_114_p8 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17826483 17826483) (.lf 19849961 20265162)) (.spT (.lf 17821419 17821419) (.lf 19859634 20255488))) (.lf 30856048 31469362)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_114_p9 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17816465 17816465) (.lf 19851098 20241534)) (.spT (.lf 17811623 17811623) (.lf 19851098 20231837))) (.lf 30856048 31444598)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_114_p10 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17806891 17806891) (.lf 19851098 20226511)) (.spT (.lf 17802269 17802269) (.lf 19851098 20216818))) (.lf 30840982 31404719)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_114_p11 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17797757 17797757) (.lf 19851098 20204436)) (.spT (.lf 17793356 17793356) (.lf 19851098 20194743))) (.lf 30840982 31392337)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_114_p12 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17789064 17789064) (.lf 19851102 20189394)) (.spT (.lf 17784882 17784882) (.lf 19851102 20179701))) (.lf 30840989 31367604)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_114_p13 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17780810 17780810) (.lf 19851102 20164642)) (.spT (.lf 17776846 17776846) (.lf 19851102 20154949))) (.lf 30840989 31342852)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_114_p14 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17772992 17772992) (.lf 19851102 20149583)) (.spT (.lf 17769246 17769246) (.lf 19851102 20139890))) (.lf 30840989 31318100)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_114_p15 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17765610 17765610) (.lf 19851102 20134524)) (.spT (.lf 17762082 17762082) (.lf 19851102 20124831))) (.lf 30840989 31293348)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_114 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17922804 17922804) (.lf 19898451 20438436)) (.spT (.lf 17915930 17915930) (.lf 19888759 20419051))) (.lf 30866733 31752930)) (.spT (.spC (.spT (.lf 17909172 17909172) (.lf 19898427 20423371)) (.spT (.lf 17902528 17902528) (.lf 19888740 20403996))) (.lf 30950870 31712968))) (.spC (.spT (.spC (.spT (.lf 17895999 17895999) (.lf 19890846 20401442)) (.spT (.lf 17889584 17889584) (.lf 19881115 20381980))) (.lf 30935765 31685432)) (.spT (.spC (.spT (.lf 17883283 17883283) (.lf 19888716 20376557)) (.spT (.lf 17877096 17877096) (.lf 19879033 20357191))) (.lf 30935765 31660644)))) (.spC (.spC (.spT (.spC (.spT (.lf 17871022 17871022) (.lf 19878995 20342085)) (.spT (.lf 17865061 17865061) (.lf 19878995 20342085))) (.lf 30920645 31620657)) (.spT (.spC (.spT (.lf 17859213 17859213) (.lf 19859639 20317309)) (.spT (.lf 17853478 17853478) (.lf 19859639 20317309))) (.lf 30920645 31595881))) (.spC (.spT (.spC (.spT (.lf 17847855 17847855) (.lf 19859639 20302229)) (.spT (.lf 17842345 17842345) (.lf 19859639 20292551))) (.lf 30920645 31571123)) (.spT (.spC (.spT (.lf 17836946 17836946) (.lf 19869294 20289881)) (.spT (.lf 17831659 17831659) (.lf 19849947 20270534))) (.lf 30856026 31494074))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17826483 17826483) (.lf 19849961 20265162)) (.spT (.lf 17821419 17821419) (.lf 19859634 20255488))) (.lf 30856048 31469362)) (.spT (.spC (.spT (.lf 17816465 17816465) (.lf 19851098 20241534)) (.spT (.lf 17811623 17811623) (.lf 19851098 20231837))) (.lf 30856048 31444598))) (.spC (.spT (.spC (.spT (.lf 17806891 17806891) (.lf 19851098 20226511)) (.spT (.lf 17802269 17802269) (.lf 19851098 20216818))) (.lf 30840982 31404719)) (.spT (.spC (.spT (.lf 17797757 17797757) (.lf 19851098 20204436)) (.spT (.lf 17793356 17793356) (.lf 19851098 20194743))) (.lf 30840982 31392337)))) (.spC (.spC (.spT (.spC (.spT (.lf 17789064 17789064) (.lf 19851102 20189394)) (.spT (.lf 17784882 17784882) (.lf 19851102 20179701))) (.lf 30840989 31367604)) (.spT (.spC (.spT (.lf 17780810 17780810) (.lf 19851102 20164642)) (.spT (.lf 17776846 17776846) (.lf 19851102 20154949))) (.lf 30840989 31342852))) (.spC (.spT (.spC (.spT (.lf 17772992 17772992) (.lf 19851102 20149583)) (.spT (.lf 17769246 17769246) (.lf 19851102 20139890))) (.lf 30840989 31318100)) (.spT (.spC (.spT (.lf 17765610 17765610) (.lf 19851102 20134524)) (.spT (.lf 17762082 17762082) (.lf 19851102 20124831))) (.lf 30840989 31293348)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩) (by decide +kernel) c4_B4_sub_114_p0 c4_B4_sub_114_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩) (by decide +kernel) c4_B4_sub_114_p2 c4_B4_sub_114_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩) (by decide +kernel) c4_B4_sub_114_p4 c4_B4_sub_114_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩) (by decide +kernel) c4_B4_sub_114_p6 c4_B4_sub_114_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩) (by decide +kernel) c4_B4_sub_114_p8 c4_B4_sub_114_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩) (by decide +kernel) c4_B4_sub_114_p10 c4_B4_sub_114_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩) (by decide +kernel) c4_B4_sub_114_p12 c4_B4_sub_114_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩) (by decide +kernel) c4_B4_sub_114_p14 c4_B4_sub_114_p15))))

private theorem c4_B4_sub_115_p0 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17758662 17758662) (.lf 19851102 20112389)) (.spT (.lf 17755351 17755351) (.lf 19851102 20112389))) (.lf 30840989 31231402)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_115_p1 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17752148 17752148) (.lf 19851102 20098369)) (.spT (.lf 17749053 17749053) (.lf 19851102 20088676))) (.lf 30840989 31206650)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_115_p2 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17746066 17746066) (.lf 19851098 20083311)) (.spT (.lf 17743187 17743187) (.lf 19851098 20073618))) (.lf 30840982 31181896)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_115_p3 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17740415 17740415) (.lf 19851098 20068216)) (.spT (.lf 17737751 17737751) (.lf 19860795 20068216))) (.lf 30856048 31172223)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_115_p4 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17735195 17735195) (.lf 19860800 20055826)) (.spT (.lf 17732746 17732746) (.lf 19860800 20046129))) (.lf 30856056 31159836)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_115_p5 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17730404 17730404) (.lf 19860800 20040760)) (.spT (.lf 17728169 17728169) (.lf 19860800 20031062))) (.lf 30856056 31135072)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_115_p6 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17726041 17726041) (.lf 19860795 20025675)) (.spT (.lf 17724020 17724020) (.lf 19870498 20025675))) (.lf 30871122 31125405)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_115_p7 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17722106 17722106) (.lf 19870498 20020304)) (.spT (.lf 17720299 17720299) (.lf 19870498 20010602))) (.lf 30871122 31100628)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_115_p8 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17718598 17718598) (.lf 19870450 20005312)) (.spT (.lf 17717004 17717004) (.lf 19870450 19995605))) (.lf 30886130 31091023)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_115_p9 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17715517 17715517) (.lf 19880157 19992918)) (.spT (.lf 17714136 17714136) (.lf 19880157 19983211))) (.lf 30886130 31078629)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_115_p10 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17712861 17712861) (.lf 19880153 19977828)) (.spT (.lf 17711693 17711693) (.lf 19889864 19977828))) (.lf 30901211 31019351)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_115_p11 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17710632 17710632) (.lf 19889864 19965428)) (.spT (.lf 17709676 17709676) (.lf 19889864 19965428))) (.lf 30901211 31006951)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_115_p12 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17708827 17708827) (.lf 19899572 19961078)) (.spT (.lf 17708084 17708084) (.lf 19899572 19951362))) (.lf 30916292 30997232)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_115_p13 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17707447 17707447) (.lf 19899567 19945973)) (.spT (.lf 17706917 17706917) (.lf 19909288 19945973))) (.lf 30931388 30987515)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_115_p14 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17706492 17706492) (.lf 19909298 19940576)) (.spT (.lf 17706174 17706174) (.lf 19909298 19930850))) (.lf 30946513 30977792)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_115_p15 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17705962 17705962) (.lf 19919024 19928158)) (.spT (.lf 17705856 17705856) (.lf 19919024 19928158))) (.lf 30946513 30965374)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_115 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17758662 17758662) (.lf 19851102 20112389)) (.spT (.lf 17755351 17755351) (.lf 19851102 20112389))) (.lf 30840989 31231402)) (.spT (.spC (.spT (.lf 17752148 17752148) (.lf 19851102 20098369)) (.spT (.lf 17749053 17749053) (.lf 19851102 20088676))) (.lf 30840989 31206650))) (.spC (.spT (.spC (.spT (.lf 17746066 17746066) (.lf 19851098 20083311)) (.spT (.lf 17743187 17743187) (.lf 19851098 20073618))) (.lf 30840982 31181896)) (.spT (.spC (.spT (.lf 17740415 17740415) (.lf 19851098 20068216)) (.spT (.lf 17737751 17737751) (.lf 19860795 20068216))) (.lf 30856048 31172223)))) (.spC (.spC (.spT (.spC (.spT (.lf 17735195 17735195) (.lf 19860800 20055826)) (.spT (.lf 17732746 17732746) (.lf 19860800 20046129))) (.lf 30856056 31159836)) (.spT (.spC (.spT (.lf 17730404 17730404) (.lf 19860800 20040760)) (.spT (.lf 17728169 17728169) (.lf 19860800 20031062))) (.lf 30856056 31135072))) (.spC (.spT (.spC (.spT (.lf 17726041 17726041) (.lf 19860795 20025675)) (.spT (.lf 17724020 17724020) (.lf 19870498 20025675))) (.lf 30871122 31125405)) (.spT (.spC (.spT (.lf 17722106 17722106) (.lf 19870498 20020304)) (.spT (.lf 17720299 17720299) (.lf 19870498 20010602))) (.lf 30871122 31100628))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17718598 17718598) (.lf 19870450 20005312)) (.spT (.lf 17717004 17717004) (.lf 19870450 19995605))) (.lf 30886130 31091023)) (.spT (.spC (.spT (.lf 17715517 17715517) (.lf 19880157 19992918)) (.spT (.lf 17714136 17714136) (.lf 19880157 19983211))) (.lf 30886130 31078629))) (.spC (.spT (.spC (.spT (.lf 17712861 17712861) (.lf 19880153 19977828)) (.spT (.lf 17711693 17711693) (.lf 19889864 19977828))) (.lf 30901211 31019351)) (.spT (.spC (.spT (.lf 17710632 17710632) (.lf 19889864 19965428)) (.spT (.lf 17709676 17709676) (.lf 19889864 19965428))) (.lf 30901211 31006951)))) (.spC (.spC (.spT (.spC (.spT (.lf 17708827 17708827) (.lf 19899572 19961078)) (.spT (.lf 17708084 17708084) (.lf 19899572 19951362))) (.lf 30916292 30997232)) (.spT (.spC (.spT (.lf 17707447 17707447) (.lf 19899567 19945973)) (.spT (.lf 17706917 17706917) (.lf 19909288 19945973))) (.lf 30931388 30987515))) (.spC (.spT (.spC (.spT (.lf 17706492 17706492) (.lf 19909298 19940576)) (.spT (.lf 17706174 17706174) (.lf 19909298 19930850))) (.lf 30946513 30977792)) (.spT (.spC (.spT (.lf 17705962 17705962) (.lf 19919024 19928158)) (.spT (.lf 17705856 17705856) (.lf 19919024 19928158))) (.lf 30946513 30965374)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩) (by decide +kernel) c4_B4_sub_115_p0 c4_B4_sub_115_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩) (by decide +kernel) c4_B4_sub_115_p2 c4_B4_sub_115_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩) (by decide +kernel) c4_B4_sub_115_p4 c4_B4_sub_115_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩) (by decide +kernel) c4_B4_sub_115_p6 c4_B4_sub_115_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩) (by decide +kernel) c4_B4_sub_115_p8 c4_B4_sub_115_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩) (by decide +kernel) c4_B4_sub_115_p10 c4_B4_sub_115_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩) (by decide +kernel) c4_B4_sub_115_p12 c4_B4_sub_115_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩) (by decide +kernel) c4_B4_sub_115_p14 c4_B4_sub_115_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17922804 17922804) (.lf 19898451 20438436)) (.spT (.lf 17915930 17915930) (.lf 19888759 20419051))) (.lf 30866733 31752930)) (.spT (.spC (.spT (.lf 17909172 17909172) (.lf 19898427 20423371)) (.spT (.lf 17902528 17902528) (.lf 19888740 20403996))) (.lf 30950870 31712968))) (.spC (.spT (.spC (.spT (.lf 17895999 17895999) (.lf 19890846 20401442)) (.spT (.lf 17889584 17889584) (.lf 19881115 20381980))) (.lf 30935765 31685432)) (.spT (.spC (.spT (.lf 17883283 17883283) (.lf 19888716 20376557)) (.spT (.lf 17877096 17877096) (.lf 19879033 20357191))) (.lf 30935765 31660644)))) (.spC (.spC (.spT (.spC (.spT (.lf 17871022 17871022) (.lf 19878995 20342085)) (.spT (.lf 17865061 17865061) (.lf 19878995 20342085))) (.lf 30920645 31620657)) (.spT (.spC (.spT (.lf 17859213 17859213) (.lf 19859639 20317309)) (.spT (.lf 17853478 17853478) (.lf 19859639 20317309))) (.lf 30920645 31595881))) (.spC (.spT (.spC (.spT (.lf 17847855 17847855) (.lf 19859639 20302229)) (.spT (.lf 17842345 17842345) (.lf 19859639 20292551))) (.lf 30920645 31571123)) (.spT (.spC (.spT (.lf 17836946 17836946) (.lf 19869294 20289881)) (.spT (.lf 17831659 17831659) (.lf 19849947 20270534))) (.lf 30856026 31494074))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17826483 17826483) (.lf 19849961 20265162)) (.spT (.lf 17821419 17821419) (.lf 19859634 20255488))) (.lf 30856048 31469362)) (.spT (.spC (.spT (.lf 17816465 17816465) (.lf 19851098 20241534)) (.spT (.lf 17811623 17811623) (.lf 19851098 20231837))) (.lf 30856048 31444598))) (.spC (.spT (.spC (.spT (.lf 17806891 17806891) (.lf 19851098 20226511)) (.spT (.lf 17802269 17802269) (.lf 19851098 20216818))) (.lf 30840982 31404719)) (.spT (.spC (.spT (.lf 17797757 17797757) (.lf 19851098 20204436)) (.spT (.lf 17793356 17793356) (.lf 19851098 20194743))) (.lf 30840982 31392337)))) (.spC (.spC (.spT (.spC (.spT (.lf 17789064 17789064) (.lf 19851102 20189394)) (.spT (.lf 17784882 17784882) (.lf 19851102 20179701))) (.lf 30840989 31367604)) (.spT (.spC (.spT (.lf 17780810 17780810) (.lf 19851102 20164642)) (.spT (.lf 17776846 17776846) (.lf 19851102 20154949))) (.lf 30840989 31342852))) (.spC (.spT (.spC (.spT (.lf 17772992 17772992) (.lf 19851102 20149583)) (.spT (.lf 17769246 17769246) (.lf 19851102 20139890))) (.lf 30840989 31318100)) (.spT (.spC (.spT (.lf 17765610 17765610) (.lf 19851102 20134524)) (.spT (.lf 17762082 17762082) (.lf 19851102 20124831))) (.lf 30840989 31293348)))))) = true) ∧
    (evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17758662 17758662) (.lf 19851102 20112389)) (.spT (.lf 17755351 17755351) (.lf 19851102 20112389))) (.lf 30840989 31231402)) (.spT (.spC (.spT (.lf 17752148 17752148) (.lf 19851102 20098369)) (.spT (.lf 17749053 17749053) (.lf 19851102 20088676))) (.lf 30840989 31206650))) (.spC (.spT (.spC (.spT (.lf 17746066 17746066) (.lf 19851098 20083311)) (.spT (.lf 17743187 17743187) (.lf 19851098 20073618))) (.lf 30840982 31181896)) (.spT (.spC (.spT (.lf 17740415 17740415) (.lf 19851098 20068216)) (.spT (.lf 17737751 17737751) (.lf 19860795 20068216))) (.lf 30856048 31172223)))) (.spC (.spC (.spT (.spC (.spT (.lf 17735195 17735195) (.lf 19860800 20055826)) (.spT (.lf 17732746 17732746) (.lf 19860800 20046129))) (.lf 30856056 31159836)) (.spT (.spC (.spT (.lf 17730404 17730404) (.lf 19860800 20040760)) (.spT (.lf 17728169 17728169) (.lf 19860800 20031062))) (.lf 30856056 31135072))) (.spC (.spT (.spC (.spT (.lf 17726041 17726041) (.lf 19860795 20025675)) (.spT (.lf 17724020 17724020) (.lf 19870498 20025675))) (.lf 30871122 31125405)) (.spT (.spC (.spT (.lf 17722106 17722106) (.lf 19870498 20020304)) (.spT (.lf 17720299 17720299) (.lf 19870498 20010602))) (.lf 30871122 31100628))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17718598 17718598) (.lf 19870450 20005312)) (.spT (.lf 17717004 17717004) (.lf 19870450 19995605))) (.lf 30886130 31091023)) (.spT (.spC (.spT (.lf 17715517 17715517) (.lf 19880157 19992918)) (.spT (.lf 17714136 17714136) (.lf 19880157 19983211))) (.lf 30886130 31078629))) (.spC (.spT (.spC (.spT (.lf 17712861 17712861) (.lf 19880153 19977828)) (.spT (.lf 17711693 17711693) (.lf 19889864 19977828))) (.lf 30901211 31019351)) (.spT (.spC (.spT (.lf 17710632 17710632) (.lf 19889864 19965428)) (.spT (.lf 17709676 17709676) (.lf 19889864 19965428))) (.lf 30901211 31006951)))) (.spC (.spC (.spT (.spC (.spT (.lf 17708827 17708827) (.lf 19899572 19961078)) (.spT (.lf 17708084 17708084) (.lf 19899572 19951362))) (.lf 30916292 30997232)) (.spT (.spC (.spT (.lf 17707447 17707447) (.lf 19899567 19945973)) (.spT (.lf 17706917 17706917) (.lf 19909288 19945973))) (.lf 30931388 30987515))) (.spC (.spT (.spC (.spT (.lf 17706492 17706492) (.lf 19909298 19940576)) (.spT (.lf 17706174 17706174) (.lf 19909298 19930850))) (.lf 30946513 30977792)) (.spT (.spC (.spT (.lf 17705962 17705962) (.lf 19919024 19928158)) (.spT (.lf 17705856 17705856) (.lf 19919024 19928158))) (.lf 30946513 30965374)))))) = true) :=
  ⟨c4_B4_sub_114, c4_B4_sub_115⟩
