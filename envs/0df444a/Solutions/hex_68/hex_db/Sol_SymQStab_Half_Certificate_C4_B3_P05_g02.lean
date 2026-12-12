-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P05_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:26:49.365465+00:00
-- url     : https://prove2.me/submissions/10b4cf20-7f03-4377-89da-cdb12c43220a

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
import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

private theorem c4_B3_sub_120_p0 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17150618 17150618) (.lf 19363053 19756128)) (.spT (.lf 17144041 17144041) (.lf 19353603 19746678))) (.lf 30936975 30936975)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_120_p1 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17137574 17137574) (.lf 19353603 19741446)) (.spT (.lf 17131216 17131216) (.lf 19344153 19722546))) (.lf 30913638 30913638)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_120_p2 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17124968 17124968) (.lf 19344158 19719994)) (.spT (.lf 17118830 17118830) (.lf 19334713 19701103))) (.lf 30891093 30891093)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_120_p3 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17112800 17112800) (.lf 19334713 19698536)) (.spT (.lf 17106880 17106880) (.lf 19334713 19689095))) (.lf 30869337 30869337)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_120_p4 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17101067 17101067) (.lf 19325267 19677078)) (.spT (.lf 17095364 17095364) (.lf 19325267 19667641))) (.lf 30848364 30848364)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_120_p5 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17089768 17089768) (.lf 19325267 19652981)) (.spT (.lf 17084280 17084280) (.lf 19315831 19643545))) (.lf 30828172 30828172)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_120_p6 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17078899 17078899) (.lf 19315836 19640992)) (.spT (.lf 17073626 17073626) (.lf 19315836 19631560))) (.lf 30808757 30808757)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_120_p7 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17068460 17068460) (.lf 19306404 19617919)) (.spT (.lf 17063400 17063400) (.lf 19306404 19608487))) (.lf 30790115 30790115)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_120_p8 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17058448 17058448) (.lf 19306372 19604800)) (.spT (.lf 17053601 17053601) (.lf 19306372 19595373))) (.lf 30772244 30772244)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_120_p9 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17048861 17048861) (.lf 19296945 19583375)) (.spT (.lf 17044227 17044227) (.lf 19296945 19573952))) (.lf 30755140 30755140)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_120_p10 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17039699 17039699) (.lf 19296945 19568718)) (.spT (.lf 17035277 17035277) (.lf 19296945 19559296))) (.lf 30738801 30738801)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_120_p11 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17030959 17030959) (.lf 19287523 19547265)) (.spT (.lf 17026748 17026748) (.lf 19287523 19537843))) (.lf 30723223 30723223)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_120_p12 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17022641 17022641) (.lf 19287536 19535299)) (.spT (.lf 17018639 17018639) (.lf 19287536 19525882))) (.lf 30708404 30708404)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_120_p13 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17014742 17014742) (.lf 19287536 19521678)) (.spT (.lf 17010949 17010949) (.lf 19287536 19512260))) (.lf 30694341 30694341)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_120_p14 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17007261 17007261) (.lf 19287536 19509653)) (.spT (.lf 17003677 17003677) (.lf 19287536 19500235))) (.lf 30681033 30681033)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_120_p15 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17000197 17000197) (.lf 19278119 19485604)) (.spT (.lf 16996821 16996821) (.lf 19278119 19485604))) (.lf 30668476 30668476)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_120 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17150618 17150618) (.lf 19363053 19756128)) (.spT (.lf 17144041 17144041) (.lf 19353603 19746678))) (.lf 30936975 30936975)) (.spT (.spC (.spT (.lf 17137574 17137574) (.lf 19353603 19741446)) (.spT (.lf 17131216 17131216) (.lf 19344153 19722546))) (.lf 30913638 30913638))) (.spC (.spT (.spC (.spT (.lf 17124968 17124968) (.lf 19344158 19719994)) (.spT (.lf 17118830 17118830) (.lf 19334713 19701103))) (.lf 30891093 30891093)) (.spT (.spC (.spT (.lf 17112800 17112800) (.lf 19334713 19698536)) (.spT (.lf 17106880 17106880) (.lf 19334713 19689095))) (.lf 30869337 30869337)))) (.spC (.spC (.spT (.spC (.spT (.lf 17101067 17101067) (.lf 19325267 19677078)) (.spT (.lf 17095364 17095364) (.lf 19325267 19667641))) (.lf 30848364 30848364)) (.spT (.spC (.spT (.lf 17089768 17089768) (.lf 19325267 19652981)) (.spT (.lf 17084280 17084280) (.lf 19315831 19643545))) (.lf 30828172 30828172))) (.spC (.spT (.spC (.spT (.lf 17078899 17078899) (.lf 19315836 19640992)) (.spT (.lf 17073626 17073626) (.lf 19315836 19631560))) (.lf 30808757 30808757)) (.spT (.spC (.spT (.lf 17068460 17068460) (.lf 19306404 19617919)) (.spT (.lf 17063400 17063400) (.lf 19306404 19608487))) (.lf 30790115 30790115))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17058448 17058448) (.lf 19306372 19604800)) (.spT (.lf 17053601 17053601) (.lf 19306372 19595373))) (.lf 30772244 30772244)) (.spT (.spC (.spT (.lf 17048861 17048861) (.lf 19296945 19583375)) (.spT (.lf 17044227 17044227) (.lf 19296945 19573952))) (.lf 30755140 30755140))) (.spC (.spT (.spC (.spT (.lf 17039699 17039699) (.lf 19296945 19568718)) (.spT (.lf 17035277 17035277) (.lf 19296945 19559296))) (.lf 30738801 30738801)) (.spT (.spC (.spT (.lf 17030959 17030959) (.lf 19287523 19547265)) (.spT (.lf 17026748 17026748) (.lf 19287523 19537843))) (.lf 30723223 30723223)))) (.spC (.spC (.spT (.spC (.spT (.lf 17022641 17022641) (.lf 19287536 19535299)) (.spT (.lf 17018639 17018639) (.lf 19287536 19525882))) (.lf 30708404 30708404)) (.spT (.spC (.spT (.lf 17014742 17014742) (.lf 19287536 19521678)) (.spT (.lf 17010949 17010949) (.lf 19287536 19512260))) (.lf 30694341 30694341))) (.spC (.spT (.spC (.spT (.lf 17007261 17007261) (.lf 19287536 19509653)) (.spT (.lf 17003677 17003677) (.lf 19287536 19500235))) (.lf 30681033 30681033)) (.spT (.spC (.spT (.lf 17000197 17000197) (.lf 19278119 19485604)) (.spT (.lf 16996821 16996821) (.lf 19278119 19485604))) (.lf 30668476 30668476)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩) (by decide +kernel) c4_B3_sub_120_p0 c4_B3_sub_120_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩) (by decide +kernel) c4_B3_sub_120_p2 c4_B3_sub_120_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩) (by decide +kernel) c4_B3_sub_120_p4 c4_B3_sub_120_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩) (by decide +kernel) c4_B3_sub_120_p6 c4_B3_sub_120_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩) (by decide +kernel) c4_B3_sub_120_p8 c4_B3_sub_120_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩) (by decide +kernel) c4_B3_sub_120_p10 c4_B3_sub_120_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩) (by decide +kernel) c4_B3_sub_120_p12 c4_B3_sub_120_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩) (by decide +kernel) c4_B3_sub_120_p14 c4_B3_sub_120_p15))))

private theorem c4_B3_sub_121_p0 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16993549 16993549) (.lf 19278188 19473706)) (.spT (.lf 16990380 16990380) (.lf 19278188 19464288))) (.lf 30656668 30656668)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_121_p1 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16987315 16987315) (.lf 19278192 19461716)) (.spT (.lf 16984354 16984354) (.lf 19278192 19452302))) (.lf 30645609 30645609)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_121_p2 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16981495 16981495) (.lf 19278192 19449697)) (.spT (.lf 16978740 16978740) (.lf 19278192 19440284))) (.lf 30635295 30635295)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_121_p3 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16976088 16976088) (.lf 19278188 19435049)) (.spT (.lf 16973539 16973539) (.lf 19278188 19435049))) (.lf 30625725 30625725)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_121_p4 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16971092 16971092) (.lf 19278192 19423036)) (.spT (.lf 16968749 16968749) (.lf 19278192 19423036))) (.lf 30616897 30616897)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_121_p5 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16966507 16966507) (.lf 19278192 19417803)) (.spT (.lf 16964369 16964369) (.lf 19278192 19408385))) (.lf 30608810 30608810)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_121_p6 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16962333 16962333) (.lf 19287610 19405778)) (.spT (.lf 16960399 16960399) (.lf 19287610 19396361))) (.lf 30601463 30601463)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_121_p7 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16958567 16958567) (.lf 19287610 19393754)) (.spT (.lf 16956838 16956838) (.lf 19287610 19384336))) (.lf 30594854 30594854)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_121_p8 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16955211 16955211) (.lf 19287592 19381758)) (.spT (.lf 16953685 16953685) (.lf 19287592 19381758))) (.lf 30588982 30588982)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_121_p9 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16952262 16952262) (.lf 19297009 19377544)) (.spT (.lf 16950941 16950941) (.lf 19297009 19368122))) (.lf 30583846 30583846)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_121_p10 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16949721 16949721) (.lf 19297009 19365526)) (.spT (.lf 16948603 16948603) (.lf 19297009 19356103))) (.lf 30579445 30579445)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_121_p11 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16947587 16947587) (.lf 19297009 19353495)) (.spT (.lf 16946673 16946673) (.lf 19297009 19353495))) (.lf 30575780 30575780)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_121_p12 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16945861 16945861) (.lf 19297014 19348260)) (.spT (.lf 16945150 16945150) (.lf 19306441 19348260))) (.lf 30572847 30572847)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_121_p13 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16944540 16944540) (.lf 19306441 19336223)) (.spT (.lf 16944033 16944033) (.lf 19306441 19336223))) (.lf 30570649 30570649)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_121_p14 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16943627 16943627) (.lf 19315872 19333602)) (.spT (.lf 16943322 16943322) (.lf 19315872 19333602))) (.lf 30569183 30569183)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_121_p15 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16943119 16943119) (.lf 19315872 19321560)) (.spT (.lf 16943017 16943017) (.lf 19315872 19321560))) (.lf 30568451 30568451)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_121 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16993549 16993549) (.lf 19278188 19473706)) (.spT (.lf 16990380 16990380) (.lf 19278188 19464288))) (.lf 30656668 30656668)) (.spT (.spC (.spT (.lf 16987315 16987315) (.lf 19278192 19461716)) (.spT (.lf 16984354 16984354) (.lf 19278192 19452302))) (.lf 30645609 30645609))) (.spC (.spT (.spC (.spT (.lf 16981495 16981495) (.lf 19278192 19449697)) (.spT (.lf 16978740 16978740) (.lf 19278192 19440284))) (.lf 30635295 30635295)) (.spT (.spC (.spT (.lf 16976088 16976088) (.lf 19278188 19435049)) (.spT (.lf 16973539 16973539) (.lf 19278188 19435049))) (.lf 30625725 30625725)))) (.spC (.spC (.spT (.spC (.spT (.lf 16971092 16971092) (.lf 19278192 19423036)) (.spT (.lf 16968749 16968749) (.lf 19278192 19423036))) (.lf 30616897 30616897)) (.spT (.spC (.spT (.lf 16966507 16966507) (.lf 19278192 19417803)) (.spT (.lf 16964369 16964369) (.lf 19278192 19408385))) (.lf 30608810 30608810))) (.spC (.spT (.spC (.spT (.lf 16962333 16962333) (.lf 19287610 19405778)) (.spT (.lf 16960399 16960399) (.lf 19287610 19396361))) (.lf 30601463 30601463)) (.spT (.spC (.spT (.lf 16958567 16958567) (.lf 19287610 19393754)) (.spT (.lf 16956838 16956838) (.lf 19287610 19384336))) (.lf 30594854 30594854))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16955211 16955211) (.lf 19287592 19381758)) (.spT (.lf 16953685 16953685) (.lf 19287592 19381758))) (.lf 30588982 30588982)) (.spT (.spC (.spT (.lf 16952262 16952262) (.lf 19297009 19377544)) (.spT (.lf 16950941 16950941) (.lf 19297009 19368122))) (.lf 30583846 30583846))) (.spC (.spT (.spC (.spT (.lf 16949721 16949721) (.lf 19297009 19365526)) (.spT (.lf 16948603 16948603) (.lf 19297009 19356103))) (.lf 30579445 30579445)) (.spT (.spC (.spT (.lf 16947587 16947587) (.lf 19297009 19353495)) (.spT (.lf 16946673 16946673) (.lf 19297009 19353495))) (.lf 30575780 30575780)))) (.spC (.spC (.spT (.spC (.spT (.lf 16945861 16945861) (.lf 19297014 19348260)) (.spT (.lf 16945150 16945150) (.lf 19306441 19348260))) (.lf 30572847 30572847)) (.spT (.spC (.spT (.lf 16944540 16944540) (.lf 19306441 19336223)) (.spT (.lf 16944033 16944033) (.lf 19306441 19336223))) (.lf 30570649 30570649))) (.spC (.spT (.spC (.spT (.lf 16943627 16943627) (.lf 19315872 19333602)) (.spT (.lf 16943322 16943322) (.lf 19315872 19333602))) (.lf 30569183 30569183)) (.spT (.spC (.spT (.lf 16943119 16943119) (.lf 19315872 19321560)) (.spT (.lf 16943017 16943017) (.lf 19315872 19321560))) (.lf 30568451 30568451)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩) (by decide +kernel) c4_B3_sub_121_p0 c4_B3_sub_121_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩) (by decide +kernel) c4_B3_sub_121_p2 c4_B3_sub_121_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩) (by decide +kernel) c4_B3_sub_121_p4 c4_B3_sub_121_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩) (by decide +kernel) c4_B3_sub_121_p6 c4_B3_sub_121_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩) (by decide +kernel) c4_B3_sub_121_p8 c4_B3_sub_121_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩) (by decide +kernel) c4_B3_sub_121_p10 c4_B3_sub_121_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩) (by decide +kernel) c4_B3_sub_121_p12 c4_B3_sub_121_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩) (by decide +kernel) c4_B3_sub_121_p14 c4_B3_sub_121_p15))))

private theorem c4_B3_sub_122_p0 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43592543 43592543) (.lf 47409066 49452138)) (.spT (.lf 43522324 43522324) (.lf 47362814 49359633))) (.spC (.spT (.lf 43453477 43453477) (.lf 47293480 49267218)) (.spT (.lf 43385987 43385987) (.lf 47247317 49174893)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_122_p1 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43319841 43319841) (.lf 47178006 49082410)) (.spT (.lf 43255026 43255026) (.lf 47131956 48990310))) (.spC (.spT (.lf 43191530 43191530) (.lf 47062971 48898300)) (.spT (.lf 43129339 43129339) (.lf 47017011 48806380)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_122_p2 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43068443 43068443) (.lf 46971675 48715306)) (.spT (.lf 43008828 43008828) (.lf 46925849 48646567))) (.spC (.spT (.lf 42950484 42950484) (.lf 46880056 48555005)) (.spT (.lf 42893400 42893400) (.lf 46834297 48486366)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_122_p3 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42837564 42837564) (.lf 46788605 48395004)) (.spT (.lf 42782966 42782966) (.lf 46742936 48326500))) (.spC (.spT (.lf 42729596 42729596) (.lf 46674520 48235249)) (.spT (.lf 42677443 42677443) (.lf 46651730 48166879)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_122_p4 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42626499 42626499) (.lf 46605685 48097579)) (.spT (.lf 42576753 42576753) (.lf 46582928 48029309))) (.spC (.spT (.lf 42528196 42528196) (.lf 46514747 47938349)) (.spT (.lf 42480820 42480820) (.lf 46492034 47870212)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_122_p5 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42434615 42434615) (.lf 46469422 47824943)) (.spT (.lf 42389573 42389573) (.lf 46424064 47734226))) (.spC (.spT (.lf 42345686 42345686) (.lf 46401385 47688890)) (.spT (.lf 42302947 42302947) (.lf 46378739 47620953)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_122_p6 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42261346 42261346) (.lf 46333579 47553257)) (.spT (.lf 42220877 42220877) (.lf 46310955 47485386))) (.spC (.spT (.lf 42181533 42181533) (.lf 46288365 47440204)) (.spT (.lf 42143306 42143306) (.lf 46243183 47372432)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_122_p7 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42106190 42106190) (.lf 46243183 47327240)) (.spT (.lf 42070177 42070177) (.lf 46198046 47259534))) (.spC (.spT (.lf 42035263 42035263) (.lf 46175499 47214419)) (.spT (.lf 42001439 42001439) (.lf 46152953 47146779)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_122 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43592543 43592543) (.lf 47409066 49452138)) (.spT (.lf 43522324 43522324) (.lf 47362814 49359633))) (.spC (.spT (.lf 43453477 43453477) (.lf 47293480 49267218)) (.spT (.lf 43385987 43385987) (.lf 47247317 49174893)))) (.spC (.spC (.spT (.lf 43319841 43319841) (.lf 47178006 49082410)) (.spT (.lf 43255026 43255026) (.lf 47131956 48990310))) (.spC (.spT (.lf 43191530 43191530) (.lf 47062971 48898300)) (.spT (.lf 43129339 43129339) (.lf 47017011 48806380))))) (.spC (.spC (.spC (.spT (.lf 43068443 43068443) (.lf 46971675 48715306)) (.spT (.lf 43008828 43008828) (.lf 46925849 48646567))) (.spC (.spT (.lf 42950484 42950484) (.lf 46880056 48555005)) (.spT (.lf 42893400 42893400) (.lf 46834297 48486366)))) (.spC (.spC (.spT (.lf 42837564 42837564) (.lf 46788605 48395004)) (.spT (.lf 42782966 42782966) (.lf 46742936 48326500))) (.spC (.spT (.lf 42729596 42729596) (.lf 46674520 48235249)) (.spT (.lf 42677443 42677443) (.lf 46651730 48166879)))))) (.spC (.spC (.spC (.spC (.spT (.lf 42626499 42626499) (.lf 46605685 48097579)) (.spT (.lf 42576753 42576753) (.lf 46582928 48029309))) (.spC (.spT (.lf 42528196 42528196) (.lf 46514747 47938349)) (.spT (.lf 42480820 42480820) (.lf 46492034 47870212)))) (.spC (.spC (.spT (.lf 42434615 42434615) (.lf 46469422 47824943)) (.spT (.lf 42389573 42389573) (.lf 46424064 47734226))) (.spC (.spT (.lf 42345686 42345686) (.lf 46401385 47688890)) (.spT (.lf 42302947 42302947) (.lf 46378739 47620953))))) (.spC (.spC (.spC (.spT (.lf 42261346 42261346) (.lf 46333579 47553257)) (.spT (.lf 42220877 42220877) (.lf 46310955 47485386))) (.spC (.spT (.lf 42181533 42181533) (.lf 46288365 47440204)) (.spT (.lf 42143306 42143306) (.lf 46243183 47372432)))) (.spC (.spC (.spT (.lf 42106190 42106190) (.lf 46243183 47327240)) (.spT (.lf 42070177 42070177) (.lf 46198046 47259534))) (.spC (.spT (.lf 42035263 42035263) (.lf 46175499 47214419)) (.spT (.lf 42001439 42001439) (.lf 46152953 47146779))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B3_sub_122_p0 c4_B3_sub_122_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B3_sub_122_p2 c4_B3_sub_122_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B3_sub_122_p4 c4_B3_sub_122_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B3_sub_122_p6 c4_B3_sub_122_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17150618 17150618) (.lf 19363053 19756128)) (.spT (.lf 17144041 17144041) (.lf 19353603 19746678))) (.lf 30936975 30936975)) (.spT (.spC (.spT (.lf 17137574 17137574) (.lf 19353603 19741446)) (.spT (.lf 17131216 17131216) (.lf 19344153 19722546))) (.lf 30913638 30913638))) (.spC (.spT (.spC (.spT (.lf 17124968 17124968) (.lf 19344158 19719994)) (.spT (.lf 17118830 17118830) (.lf 19334713 19701103))) (.lf 30891093 30891093)) (.spT (.spC (.spT (.lf 17112800 17112800) (.lf 19334713 19698536)) (.spT (.lf 17106880 17106880) (.lf 19334713 19689095))) (.lf 30869337 30869337)))) (.spC (.spC (.spT (.spC (.spT (.lf 17101067 17101067) (.lf 19325267 19677078)) (.spT (.lf 17095364 17095364) (.lf 19325267 19667641))) (.lf 30848364 30848364)) (.spT (.spC (.spT (.lf 17089768 17089768) (.lf 19325267 19652981)) (.spT (.lf 17084280 17084280) (.lf 19315831 19643545))) (.lf 30828172 30828172))) (.spC (.spT (.spC (.spT (.lf 17078899 17078899) (.lf 19315836 19640992)) (.spT (.lf 17073626 17073626) (.lf 19315836 19631560))) (.lf 30808757 30808757)) (.spT (.spC (.spT (.lf 17068460 17068460) (.lf 19306404 19617919)) (.spT (.lf 17063400 17063400) (.lf 19306404 19608487))) (.lf 30790115 30790115))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17058448 17058448) (.lf 19306372 19604800)) (.spT (.lf 17053601 17053601) (.lf 19306372 19595373))) (.lf 30772244 30772244)) (.spT (.spC (.spT (.lf 17048861 17048861) (.lf 19296945 19583375)) (.spT (.lf 17044227 17044227) (.lf 19296945 19573952))) (.lf 30755140 30755140))) (.spC (.spT (.spC (.spT (.lf 17039699 17039699) (.lf 19296945 19568718)) (.spT (.lf 17035277 17035277) (.lf 19296945 19559296))) (.lf 30738801 30738801)) (.spT (.spC (.spT (.lf 17030959 17030959) (.lf 19287523 19547265)) (.spT (.lf 17026748 17026748) (.lf 19287523 19537843))) (.lf 30723223 30723223)))) (.spC (.spC (.spT (.spC (.spT (.lf 17022641 17022641) (.lf 19287536 19535299)) (.spT (.lf 17018639 17018639) (.lf 19287536 19525882))) (.lf 30708404 30708404)) (.spT (.spC (.spT (.lf 17014742 17014742) (.lf 19287536 19521678)) (.spT (.lf 17010949 17010949) (.lf 19287536 19512260))) (.lf 30694341 30694341))) (.spC (.spT (.spC (.spT (.lf 17007261 17007261) (.lf 19287536 19509653)) (.spT (.lf 17003677 17003677) (.lf 19287536 19500235))) (.lf 30681033 30681033)) (.spT (.spC (.spT (.lf 17000197 17000197) (.lf 19278119 19485604)) (.spT (.lf 16996821 16996821) (.lf 19278119 19485604))) (.lf 30668476 30668476)))))) = true) ∧
    (evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16993549 16993549) (.lf 19278188 19473706)) (.spT (.lf 16990380 16990380) (.lf 19278188 19464288))) (.lf 30656668 30656668)) (.spT (.spC (.spT (.lf 16987315 16987315) (.lf 19278192 19461716)) (.spT (.lf 16984354 16984354) (.lf 19278192 19452302))) (.lf 30645609 30645609))) (.spC (.spT (.spC (.spT (.lf 16981495 16981495) (.lf 19278192 19449697)) (.spT (.lf 16978740 16978740) (.lf 19278192 19440284))) (.lf 30635295 30635295)) (.spT (.spC (.spT (.lf 16976088 16976088) (.lf 19278188 19435049)) (.spT (.lf 16973539 16973539) (.lf 19278188 19435049))) (.lf 30625725 30625725)))) (.spC (.spC (.spT (.spC (.spT (.lf 16971092 16971092) (.lf 19278192 19423036)) (.spT (.lf 16968749 16968749) (.lf 19278192 19423036))) (.lf 30616897 30616897)) (.spT (.spC (.spT (.lf 16966507 16966507) (.lf 19278192 19417803)) (.spT (.lf 16964369 16964369) (.lf 19278192 19408385))) (.lf 30608810 30608810))) (.spC (.spT (.spC (.spT (.lf 16962333 16962333) (.lf 19287610 19405778)) (.spT (.lf 16960399 16960399) (.lf 19287610 19396361))) (.lf 30601463 30601463)) (.spT (.spC (.spT (.lf 16958567 16958567) (.lf 19287610 19393754)) (.spT (.lf 16956838 16956838) (.lf 19287610 19384336))) (.lf 30594854 30594854))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16955211 16955211) (.lf 19287592 19381758)) (.spT (.lf 16953685 16953685) (.lf 19287592 19381758))) (.lf 30588982 30588982)) (.spT (.spC (.spT (.lf 16952262 16952262) (.lf 19297009 19377544)) (.spT (.lf 16950941 16950941) (.lf 19297009 19368122))) (.lf 30583846 30583846))) (.spC (.spT (.spC (.spT (.lf 16949721 16949721) (.lf 19297009 19365526)) (.spT (.lf 16948603 16948603) (.lf 19297009 19356103))) (.lf 30579445 30579445)) (.spT (.spC (.spT (.lf 16947587 16947587) (.lf 19297009 19353495)) (.spT (.lf 16946673 16946673) (.lf 19297009 19353495))) (.lf 30575780 30575780)))) (.spC (.spC (.spT (.spC (.spT (.lf 16945861 16945861) (.lf 19297014 19348260)) (.spT (.lf 16945150 16945150) (.lf 19306441 19348260))) (.lf 30572847 30572847)) (.spT (.spC (.spT (.lf 16944540 16944540) (.lf 19306441 19336223)) (.spT (.lf 16944033 16944033) (.lf 19306441 19336223))) (.lf 30570649 30570649))) (.spC (.spT (.spC (.spT (.lf 16943627 16943627) (.lf 19315872 19333602)) (.spT (.lf 16943322 16943322) (.lf 19315872 19333602))) (.lf 30569183 30569183)) (.spT (.spC (.spT (.lf 16943119 16943119) (.lf 19315872 19321560)) (.spT (.lf 16943017 16943017) (.lf 19315872 19321560))) (.lf 30568451 30568451)))))) = true) ∧
    (evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43592543 43592543) (.lf 47409066 49452138)) (.spT (.lf 43522324 43522324) (.lf 47362814 49359633))) (.spC (.spT (.lf 43453477 43453477) (.lf 47293480 49267218)) (.spT (.lf 43385987 43385987) (.lf 47247317 49174893)))) (.spC (.spC (.spT (.lf 43319841 43319841) (.lf 47178006 49082410)) (.spT (.lf 43255026 43255026) (.lf 47131956 48990310))) (.spC (.spT (.lf 43191530 43191530) (.lf 47062971 48898300)) (.spT (.lf 43129339 43129339) (.lf 47017011 48806380))))) (.spC (.spC (.spC (.spT (.lf 43068443 43068443) (.lf 46971675 48715306)) (.spT (.lf 43008828 43008828) (.lf 46925849 48646567))) (.spC (.spT (.lf 42950484 42950484) (.lf 46880056 48555005)) (.spT (.lf 42893400 42893400) (.lf 46834297 48486366)))) (.spC (.spC (.spT (.lf 42837564 42837564) (.lf 46788605 48395004)) (.spT (.lf 42782966 42782966) (.lf 46742936 48326500))) (.spC (.spT (.lf 42729596 42729596) (.lf 46674520 48235249)) (.spT (.lf 42677443 42677443) (.lf 46651730 48166879)))))) (.spC (.spC (.spC (.spC (.spT (.lf 42626499 42626499) (.lf 46605685 48097579)) (.spT (.lf 42576753 42576753) (.lf 46582928 48029309))) (.spC (.spT (.lf 42528196 42528196) (.lf 46514747 47938349)) (.spT (.lf 42480820 42480820) (.lf 46492034 47870212)))) (.spC (.spC (.spT (.lf 42434615 42434615) (.lf 46469422 47824943)) (.spT (.lf 42389573 42389573) (.lf 46424064 47734226))) (.spC (.spT (.lf 42345686 42345686) (.lf 46401385 47688890)) (.spT (.lf 42302947 42302947) (.lf 46378739 47620953))))) (.spC (.spC (.spC (.spT (.lf 42261346 42261346) (.lf 46333579 47553257)) (.spT (.lf 42220877 42220877) (.lf 46310955 47485386))) (.spC (.spT (.lf 42181533 42181533) (.lf 46288365 47440204)) (.spT (.lf 42143306 42143306) (.lf 46243183 47372432)))) (.spC (.spC (.spT (.lf 42106190 42106190) (.lf 46243183 47327240)) (.spT (.lf 42070177 42070177) (.lf 46198046 47259534))) (.spC (.spT (.lf 42035263 42035263) (.lf 46175499 47214419)) (.spT (.lf 42001439 42001439) (.lf 46152953 47146779))))))) = true) :=
  ⟨c4_B3_sub_120, c4_B3_sub_121, c4_B3_sub_122⟩
