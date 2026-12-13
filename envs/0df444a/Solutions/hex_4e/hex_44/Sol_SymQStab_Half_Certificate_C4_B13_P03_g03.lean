-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P03_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:27:03.140824+00:00
-- url     : https://prove2.me/submissions/8ba3aa9f-144b-4c4a-b3d2-42e69fe98bef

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
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

private theorem c4_B13_sub_101_p0 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15923731 16978634) (.lf 18529433 19729097)) (.spT (.lf 15939328 16957792) (.lf 18547581 19710949))) (.lf 28754159 30639035)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_101_p1 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15929876 16946747) (.lf 18536584 19698272)) (.spT (.lf 15937640 16927340) (.lf 18545617 19680205))) (.lf 28768200 30595470)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_101_p2 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15947111 16915761) (.lf 18556638 19670262)) (.spT (.lf 15947111 16897604) (.lf 18556638 19652105))) (.lf 28860702 30549213)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_101_p3 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15939290 16879759) (.lf 18547537 19632909)) (.spT (.lf 15939290 16861593) (.lf 18547537 19614743))) (.lf 28782253 30517174)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_101_p4 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15953181 16849012) (.lf 18563701 19604562)) (.spT (.lf 16025695 16903451) (.lf 18563701 19586486))) (.lf 28874780 30470925)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_101_p5 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16025726 16881537) (.lf 18563737 19564577)) (.spT (.lf 15953211 16863444) (.lf 18563737 19546484))) (.lf 28810340 30348914)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_101_p6 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16027381 16855087) (.lf 18565654 19538405)) (.spT (.lf 16027381 16836904) (.lf 18565654 19520221))) (.lf 28810368 30302578)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_101_p7 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15962650 16816406) (.lf 18574719 19501033)) (.spT (.lf 15962650 16798213) (.lf 18574719 19482840))) (.lf 28824435 30270462)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_101_p8 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15970490 16786760) (.lf 18583842 19472706)) (.spT (.lf 15970490 16768568) (.lf 18583842 19454514))) (.lf 28917160 30223958)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_101_p9 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16043064 16749364) (.lf 18583820 19435307)) (.spT (.lf 15986112 16737633) (.lf 18602022 19426206))) (.lf 28931287 30191811)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_101_p10 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15992198 16726445) (.lf 18609103 19416042)) (.spT (.lf 15992198 16708325) (.lf 18609103 19397922))) (.lf 28945399 30159673)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_101_p11 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16057087 16690324) (.lf 18600065 19378615)) (.spT (.lf 16000010 16669575) (.lf 18618194 19360486))) (.lf 28913130 30081085)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_101_p12 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16073673 16666888) (.lf 18619277 19357955)) (.spT (.lf 16073673 16648705) (.lf 18619277 19339773))) (.lf 28927207 30037342)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_101_p13 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16008758 16637220) (.lf 18628373 19329602)) (.spT (.lf 16016575 16617713) (.lf 18637469 19311410))) (.lf 28941338 30005109)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_101_p14 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16045869 16636852) (.lf 18629217 19292971)) (.spT (.lf 16025164 16588707) (.lf 18647464 19283848))) (.lf 28955483 29972811)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_101_p15 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16061546 16605794) (.lf 18647419 19264508)) (.spT (.lf 16061546 16605794) (.lf 18647419 19264508))) (.lf 28937251 29908260)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_101 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15923731 16978634) (.lf 18529433 19729097)) (.spT (.lf 15939328 16957792) (.lf 18547581 19710949))) (.lf 28754159 30639035)) (.spT (.spC (.spT (.lf 15929876 16946747) (.lf 18536584 19698272)) (.spT (.lf 15937640 16927340) (.lf 18545617 19680205))) (.lf 28768200 30595470))) (.spC (.spT (.spC (.spT (.lf 15947111 16915761) (.lf 18556638 19670262)) (.spT (.lf 15947111 16897604) (.lf 18556638 19652105))) (.lf 28860702 30549213)) (.spT (.spC (.spT (.lf 15939290 16879759) (.lf 18547537 19632909)) (.spT (.lf 15939290 16861593) (.lf 18547537 19614743))) (.lf 28782253 30517174)))) (.spC (.spC (.spT (.spC (.spT (.lf 15953181 16849012) (.lf 18563701 19604562)) (.spT (.lf 16025695 16903451) (.lf 18563701 19586486))) (.lf 28874780 30470925)) (.spT (.spC (.spT (.lf 16025726 16881537) (.lf 18563737 19564577)) (.spT (.lf 15953211 16863444) (.lf 18563737 19546484))) (.lf 28810340 30348914))) (.spC (.spT (.spC (.spT (.lf 16027381 16855087) (.lf 18565654 19538405)) (.spT (.lf 16027381 16836904) (.lf 18565654 19520221))) (.lf 28810368 30302578)) (.spT (.spC (.spT (.lf 15962650 16816406) (.lf 18574719 19501033)) (.spT (.lf 15962650 16798213) (.lf 18574719 19482840))) (.lf 28824435 30270462))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15970490 16786760) (.lf 18583842 19472706)) (.spT (.lf 15970490 16768568) (.lf 18583842 19454514))) (.lf 28917160 30223958)) (.spT (.spC (.spT (.lf 16043064 16749364) (.lf 18583820 19435307)) (.spT (.lf 15986112 16737633) (.lf 18602022 19426206))) (.lf 28931287 30191811))) (.spC (.spT (.spC (.spT (.lf 15992198 16726445) (.lf 18609103 19416042)) (.spT (.lf 15992198 16708325) (.lf 18609103 19397922))) (.lf 28945399 30159673)) (.spT (.spC (.spT (.lf 16057087 16690324) (.lf 18600065 19378615)) (.spT (.lf 16000010 16669575) (.lf 18618194 19360486))) (.lf 28913130 30081085)))) (.spC (.spC (.spT (.spC (.spT (.lf 16073673 16666888) (.lf 18619277 19357955)) (.spT (.lf 16073673 16648705) (.lf 18619277 19339773))) (.lf 28927207 30037342)) (.spT (.spC (.spT (.lf 16008758 16637220) (.lf 18628373 19329602)) (.spT (.lf 16016575 16617713) (.lf 18637469 19311410))) (.lf 28941338 30005109))) (.spC (.spT (.spC (.spT (.lf 16045869 16636852) (.lf 18629217 19292971)) (.spT (.lf 16025164 16588707) (.lf 18647464 19283848))) (.lf 28955483 29972811)) (.spT (.spC (.spT (.lf 16061546 16605794) (.lf 18647419 19264508)) (.spT (.lf 16061546 16605794) (.lf 18647419 19264508))) (.lf 28937251 29908260)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩) (by decide +kernel) c4_B13_sub_101_p0 c4_B13_sub_101_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩) (by decide +kernel) c4_B13_sub_101_p2 c4_B13_sub_101_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩) (by decide +kernel) c4_B13_sub_101_p4 c4_B13_sub_101_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩) (by decide +kernel) c4_B13_sub_101_p6 c4_B13_sub_101_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩) (by decide +kernel) c4_B13_sub_101_p8 c4_B13_sub_101_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩) (by decide +kernel) c4_B13_sub_101_p10 c4_B13_sub_101_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩) (by decide +kernel) c4_B13_sub_101_p12 c4_B13_sub_101_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩) (by decide +kernel) c4_B13_sub_101_p14 c4_B13_sub_101_p15))))

private theorem c4_B13_sub_102_p0 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16069156 16585865) (.lf 18656254 19245839)) (.spT (.lf 16069156 16567592) (.lf 18656254 19227566))) (.lf 28950962 29876361)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_102_p1 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16077003 16547058) (.lf 18665364 19208330)) (.spT (.lf 16092749 16544451) (.lf 18683645 19208330))) (.lf 28965098 29844043)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_102_p2 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16084849 16526518) (.lf 18674473 19189089)) (.spT (.lf 16100603 16514765) (.lf 18692763 19179944))) (.lf 29072415 29811702)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_102_p3 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16098925 16502236) (.lf 18690815 19167138)) (.spT (.lf 16106770 16491829) (.lf 18699923 19158029))) (.lf 29007562 29781917)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_102_p4 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16122507 16478907) (.lf 18718194 19147712)) (.spT (.lf 16122507 16497240) (.lf 18718194 19129486))) (.lf 29115085 29749464)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_102_p5 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16122545 16486958) (.lf 18718239 19119210)) (.spT (.lf 16122545 16468714) (.lf 18718239 19100966))) (.lf 29143531 29731320)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_102_p6 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16139230 16465969) (.lf 18737609 19100945)) (.spT (.lf 16139230 16447670) (.lf 18737609 19082647))) (.lf 29111048 29652144)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_102_p7 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16147110 16436157) (.lf 18746758 19072420)) (.spT (.lf 16154998 16425711) (.lf 18755916 19063262))) (.lf 29139491 29633928)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_102_p8 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16162810 16414368) (.lf 18764985 19053194)) (.spT (.lf 16170702 16403917) (.lf 18774148 19044031))) (.lf 29153581 29601484)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_102_p9 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16170702 16385514) (.lf 18774148 19025629)) (.spT (.lf 16186501 16392115) (.lf 18792491 19016457))) (.lf 29182065 29536400)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_102_p10 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16186501 16363540) (.lf 18792491 19006234)) (.spT (.lf 16194408 16353068) (.lf 18801671 18997053))) (.lf 29210577 29518093)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_102_p11 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16202316 16359922) (.lf 18810852 18986828)) (.spT (.lf 16210231 16349449) (.lf 18820041 18977639))) (.lf 29239117 29499769)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_102_p12 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16218135 16338000) (.lf 18829217 18967471)) (.spT (.lf 16226054 16327522) (.lf 18838411 18958277))) (.lf 29253373 29467150)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_102_p13 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16226054 16335706) (.lf 18838411 18948064)) (.spT (.lf 16241907 16305536) (.lf 18856817 18938861))) (.lf 29281955 29448799)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_102_p14 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16249842 16313448) (.lf 18866029 18929635)) (.spT (.lf 16257776 16302958) (.lf 18875241 18920423))) (.lf 29310564 29383382)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_102_p15 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16265718 16291466) (.lf 18884462 18910210)) (.spT (.lf 16273661 16280966) (.lf 18893683 18900989))) (.lf 29339202 29364949)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_102 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16069156 16585865) (.lf 18656254 19245839)) (.spT (.lf 16069156 16567592) (.lf 18656254 19227566))) (.lf 28950962 29876361)) (.spT (.spC (.spT (.lf 16077003 16547058) (.lf 18665364 19208330)) (.spT (.lf 16092749 16544451) (.lf 18683645 19208330))) (.lf 28965098 29844043))) (.spC (.spT (.spC (.spT (.lf 16084849 16526518) (.lf 18674473 19189089)) (.spT (.lf 16100603 16514765) (.lf 18692763 19179944))) (.lf 29072415 29811702)) (.spT (.spC (.spT (.lf 16098925 16502236) (.lf 18690815 19167138)) (.spT (.lf 16106770 16491829) (.lf 18699923 19158029))) (.lf 29007562 29781917)))) (.spC (.spC (.spT (.spC (.spT (.lf 16122507 16478907) (.lf 18718194 19147712)) (.spT (.lf 16122507 16497240) (.lf 18718194 19129486))) (.lf 29115085 29749464)) (.spT (.spC (.spT (.lf 16122545 16486958) (.lf 18718239 19119210)) (.spT (.lf 16122545 16468714) (.lf 18718239 19100966))) (.lf 29143531 29731320))) (.spC (.spT (.spC (.spT (.lf 16139230 16465969) (.lf 18737609 19100945)) (.spT (.lf 16139230 16447670) (.lf 18737609 19082647))) (.lf 29111048 29652144)) (.spT (.spC (.spT (.lf 16147110 16436157) (.lf 18746758 19072420)) (.spT (.lf 16154998 16425711) (.lf 18755916 19063262))) (.lf 29139491 29633928))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16162810 16414368) (.lf 18764985 19053194)) (.spT (.lf 16170702 16403917) (.lf 18774148 19044031))) (.lf 29153581 29601484)) (.spT (.spC (.spT (.lf 16170702 16385514) (.lf 18774148 19025629)) (.spT (.lf 16186501 16392115) (.lf 18792491 19016457))) (.lf 29182065 29536400))) (.spC (.spT (.spC (.spT (.lf 16186501 16363540) (.lf 18792491 19006234)) (.spT (.lf 16194408 16353068) (.lf 18801671 18997053))) (.lf 29210577 29518093)) (.spT (.spC (.spT (.lf 16202316 16359922) (.lf 18810852 18986828)) (.spT (.lf 16210231 16349449) (.lf 18820041 18977639))) (.lf 29239117 29499769)))) (.spC (.spC (.spT (.spC (.spT (.lf 16218135 16338000) (.lf 18829217 18967471)) (.spT (.lf 16226054 16327522) (.lf 18838411 18958277))) (.lf 29253373 29467150)) (.spT (.spC (.spT (.lf 16226054 16335706) (.lf 18838411 18948064)) (.spT (.lf 16241907 16305536) (.lf 18856817 18938861))) (.lf 29281955 29448799))) (.spC (.spT (.spC (.spT (.lf 16249842 16313448) (.lf 18866029 18929635)) (.spT (.lf 16257776 16302958) (.lf 18875241 18920423))) (.lf 29310564 29383382)) (.spT (.spC (.spT (.lf 16265718 16291466) (.lf 18884462 18910210)) (.spT (.lf 16273661 16280966) (.lf 18893683 18900989))) (.lf 29339202 29364949)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩) (by decide +kernel) c4_B13_sub_102_p0 c4_B13_sub_102_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩) (by decide +kernel) c4_B13_sub_102_p2 c4_B13_sub_102_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩) (by decide +kernel) c4_B13_sub_102_p4 c4_B13_sub_102_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩) (by decide +kernel) c4_B13_sub_102_p6 c4_B13_sub_102_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩) (by decide +kernel) c4_B13_sub_102_p8 c4_B13_sub_102_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩) (by decide +kernel) c4_B13_sub_102_p10 c4_B13_sub_102_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩) (by decide +kernel) c4_B13_sub_102_p12 c4_B13_sub_102_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩) (by decide +kernel) c4_B13_sub_102_p14 c4_B13_sub_102_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15923731 16978634) (.lf 18529433 19729097)) (.spT (.lf 15939328 16957792) (.lf 18547581 19710949))) (.lf 28754159 30639035)) (.spT (.spC (.spT (.lf 15929876 16946747) (.lf 18536584 19698272)) (.spT (.lf 15937640 16927340) (.lf 18545617 19680205))) (.lf 28768200 30595470))) (.spC (.spT (.spC (.spT (.lf 15947111 16915761) (.lf 18556638 19670262)) (.spT (.lf 15947111 16897604) (.lf 18556638 19652105))) (.lf 28860702 30549213)) (.spT (.spC (.spT (.lf 15939290 16879759) (.lf 18547537 19632909)) (.spT (.lf 15939290 16861593) (.lf 18547537 19614743))) (.lf 28782253 30517174)))) (.spC (.spC (.spT (.spC (.spT (.lf 15953181 16849012) (.lf 18563701 19604562)) (.spT (.lf 16025695 16903451) (.lf 18563701 19586486))) (.lf 28874780 30470925)) (.spT (.spC (.spT (.lf 16025726 16881537) (.lf 18563737 19564577)) (.spT (.lf 15953211 16863444) (.lf 18563737 19546484))) (.lf 28810340 30348914))) (.spC (.spT (.spC (.spT (.lf 16027381 16855087) (.lf 18565654 19538405)) (.spT (.lf 16027381 16836904) (.lf 18565654 19520221))) (.lf 28810368 30302578)) (.spT (.spC (.spT (.lf 15962650 16816406) (.lf 18574719 19501033)) (.spT (.lf 15962650 16798213) (.lf 18574719 19482840))) (.lf 28824435 30270462))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15970490 16786760) (.lf 18583842 19472706)) (.spT (.lf 15970490 16768568) (.lf 18583842 19454514))) (.lf 28917160 30223958)) (.spT (.spC (.spT (.lf 16043064 16749364) (.lf 18583820 19435307)) (.spT (.lf 15986112 16737633) (.lf 18602022 19426206))) (.lf 28931287 30191811))) (.spC (.spT (.spC (.spT (.lf 15992198 16726445) (.lf 18609103 19416042)) (.spT (.lf 15992198 16708325) (.lf 18609103 19397922))) (.lf 28945399 30159673)) (.spT (.spC (.spT (.lf 16057087 16690324) (.lf 18600065 19378615)) (.spT (.lf 16000010 16669575) (.lf 18618194 19360486))) (.lf 28913130 30081085)))) (.spC (.spC (.spT (.spC (.spT (.lf 16073673 16666888) (.lf 18619277 19357955)) (.spT (.lf 16073673 16648705) (.lf 18619277 19339773))) (.lf 28927207 30037342)) (.spT (.spC (.spT (.lf 16008758 16637220) (.lf 18628373 19329602)) (.spT (.lf 16016575 16617713) (.lf 18637469 19311410))) (.lf 28941338 30005109))) (.spC (.spT (.spC (.spT (.lf 16045869 16636852) (.lf 18629217 19292971)) (.spT (.lf 16025164 16588707) (.lf 18647464 19283848))) (.lf 28955483 29972811)) (.spT (.spC (.spT (.lf 16061546 16605794) (.lf 18647419 19264508)) (.spT (.lf 16061546 16605794) (.lf 18647419 19264508))) (.lf 28937251 29908260)))))) = true) ∧
    (evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16069156 16585865) (.lf 18656254 19245839)) (.spT (.lf 16069156 16567592) (.lf 18656254 19227566))) (.lf 28950962 29876361)) (.spT (.spC (.spT (.lf 16077003 16547058) (.lf 18665364 19208330)) (.spT (.lf 16092749 16544451) (.lf 18683645 19208330))) (.lf 28965098 29844043))) (.spC (.spT (.spC (.spT (.lf 16084849 16526518) (.lf 18674473 19189089)) (.spT (.lf 16100603 16514765) (.lf 18692763 19179944))) (.lf 29072415 29811702)) (.spT (.spC (.spT (.lf 16098925 16502236) (.lf 18690815 19167138)) (.spT (.lf 16106770 16491829) (.lf 18699923 19158029))) (.lf 29007562 29781917)))) (.spC (.spC (.spT (.spC (.spT (.lf 16122507 16478907) (.lf 18718194 19147712)) (.spT (.lf 16122507 16497240) (.lf 18718194 19129486))) (.lf 29115085 29749464)) (.spT (.spC (.spT (.lf 16122545 16486958) (.lf 18718239 19119210)) (.spT (.lf 16122545 16468714) (.lf 18718239 19100966))) (.lf 29143531 29731320))) (.spC (.spT (.spC (.spT (.lf 16139230 16465969) (.lf 18737609 19100945)) (.spT (.lf 16139230 16447670) (.lf 18737609 19082647))) (.lf 29111048 29652144)) (.spT (.spC (.spT (.lf 16147110 16436157) (.lf 18746758 19072420)) (.spT (.lf 16154998 16425711) (.lf 18755916 19063262))) (.lf 29139491 29633928))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16162810 16414368) (.lf 18764985 19053194)) (.spT (.lf 16170702 16403917) (.lf 18774148 19044031))) (.lf 29153581 29601484)) (.spT (.spC (.spT (.lf 16170702 16385514) (.lf 18774148 19025629)) (.spT (.lf 16186501 16392115) (.lf 18792491 19016457))) (.lf 29182065 29536400))) (.spC (.spT (.spC (.spT (.lf 16186501 16363540) (.lf 18792491 19006234)) (.spT (.lf 16194408 16353068) (.lf 18801671 18997053))) (.lf 29210577 29518093)) (.spT (.spC (.spT (.lf 16202316 16359922) (.lf 18810852 18986828)) (.spT (.lf 16210231 16349449) (.lf 18820041 18977639))) (.lf 29239117 29499769)))) (.spC (.spC (.spT (.spC (.spT (.lf 16218135 16338000) (.lf 18829217 18967471)) (.spT (.lf 16226054 16327522) (.lf 18838411 18958277))) (.lf 29253373 29467150)) (.spT (.spC (.spT (.lf 16226054 16335706) (.lf 18838411 18948064)) (.spT (.lf 16241907 16305536) (.lf 18856817 18938861))) (.lf 29281955 29448799))) (.spC (.spT (.spC (.spT (.lf 16249842 16313448) (.lf 18866029 18929635)) (.spT (.lf 16257776 16302958) (.lf 18875241 18920423))) (.lf 29310564 29383382)) (.spT (.spC (.spT (.lf 16265718 16291466) (.lf 18884462 18910210)) (.spT (.lf 16273661 16280966) (.lf 18893683 18900989))) (.lf 29339202 29364949)))))) = true) :=
  ⟨c4_B13_sub_101, c4_B13_sub_102⟩
