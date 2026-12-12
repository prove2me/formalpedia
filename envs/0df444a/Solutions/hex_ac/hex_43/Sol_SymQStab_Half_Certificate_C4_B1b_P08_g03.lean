-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P08_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:43:14.271477+00:00
-- url     : https://prove2.me/submissions/c11e721a-6bcf-449e-ba84-c691d540fe84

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

private theorem c4_B1b_sub_165_p0 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16362987 16362987) (.lf 21626551 21626551)) (.spT (.lf 16358338 16358338) (.lf 21620407 21620407))) (.spC (.spT (.lf 26890116 26890116) (.lf 29277617 29500948)) (.spT (.lf 26882476 26882476) (.lf 29263328 29486659)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_165_p1 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16353791 16353791) (.lf 21614398 21614398)) (.spT (.lf 16349346 16349346) (.lf 21608523 21608523))) (.spC (.spT (.lf 26875004 26875004) (.lf 29263321 29474893)) (.spT (.lf 26867699 26867699) (.lf 29263321 29474893)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_165_p2 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16345003 16345003) (.lf 21602782 21602782)) (.spT (.lf 16340760 16340760) (.lf 21597175 21597175))) (.spC (.spT (.lf 26860561 26860561) (.lf 29249039 29463156)) (.spT (.lf 26853590 26853590) (.lf 29249039 29448875)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_165_p3 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16336619 16336619) (.lf 21591702 21591702)) (.spT (.lf 16332579 16332579) (.lf 21586362 21586362))) (.spC (.spT (.lf 26846785 26846785) (.lf 29234765 29434584)) (.spT (.lf 26840145 26840145) (.lf 29234765 29434584)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_165_p4 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16328640 16328640) (.lf 21581156 21581156)) (.spT (.lf 16324801 16324801) (.lf 21576082 21576082))) (.spC (.spT (.lf 26833672 26833672) (.lf 29234772 29422855)) (.spT (.lf 26827363 26827363) (.lf 29220504 29408587)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_165_p5 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16321063 16321063) (.lf 21571141 21571141)) (.spT (.lf 16317425 16317425) (.lf 21566333 21566333))) (.spC (.spT (.lf 26821220 26821220) (.lf 29220504 29396861)) (.spT (.lf 26815241 26815241) (.lf 29220504 29396861)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_165_p6 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16313887 16313887) (.lf 21561657 21561657)) (.spT (.lf 16310449 16310449) (.lf 21557113 21557113))) (.spC (.spT (.lf 26809427 26809427) (.lf 29220504 29382590)) (.spT (.lf 26803778 26803778) (.lf 29206243 29368329)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_165_p7 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16307111 16307111) (.lf 21552701 21552701)) (.spT (.lf 16303873 16303873) (.lf 21548421 21548421))) (.spC (.spT (.lf 26798292 26798292) (.lf 29206243 29370870)) (.spT (.lf 26792970 26792970) (.lf 29206243 29356609)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_165 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16362987 16362987) (.lf 21626551 21626551)) (.spT (.lf 16358338 16358338) (.lf 21620407 21620407))) (.spC (.spT (.lf 26890116 26890116) (.lf 29277617 29500948)) (.spT (.lf 26882476 26882476) (.lf 29263328 29486659)))) (.spT (.spC (.spT (.lf 16353791 16353791) (.lf 21614398 21614398)) (.spT (.lf 16349346 16349346) (.lf 21608523 21608523))) (.spC (.spT (.lf 26875004 26875004) (.lf 29263321 29474893)) (.spT (.lf 26867699 26867699) (.lf 29263321 29474893))))) (.spC (.spT (.spC (.spT (.lf 16345003 16345003) (.lf 21602782 21602782)) (.spT (.lf 16340760 16340760) (.lf 21597175 21597175))) (.spC (.spT (.lf 26860561 26860561) (.lf 29249039 29463156)) (.spT (.lf 26853590 26853590) (.lf 29249039 29448875)))) (.spT (.spC (.spT (.lf 16336619 16336619) (.lf 21591702 21591702)) (.spT (.lf 16332579 16332579) (.lf 21586362 21586362))) (.spC (.spT (.lf 26846785 26846785) (.lf 29234765 29434584)) (.spT (.lf 26840145 26840145) (.lf 29234765 29434584)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16328640 16328640) (.lf 21581156 21581156)) (.spT (.lf 16324801 16324801) (.lf 21576082 21576082))) (.spC (.spT (.lf 26833672 26833672) (.lf 29234772 29422855)) (.spT (.lf 26827363 26827363) (.lf 29220504 29408587)))) (.spT (.spC (.spT (.lf 16321063 16321063) (.lf 21571141 21571141)) (.spT (.lf 16317425 16317425) (.lf 21566333 21566333))) (.spC (.spT (.lf 26821220 26821220) (.lf 29220504 29396861)) (.spT (.lf 26815241 26815241) (.lf 29220504 29396861))))) (.spC (.spT (.spC (.spT (.lf 16313887 16313887) (.lf 21561657 21561657)) (.spT (.lf 16310449 16310449) (.lf 21557113 21557113))) (.spC (.spT (.lf 26809427 26809427) (.lf 29220504 29382590)) (.spT (.lf 26803778 26803778) (.lf 29206243 29368329)))) (.spT (.spC (.spT (.lf 16307111 16307111) (.lf 21552701 21552701)) (.spT (.lf 16303873 16303873) (.lf 21548421 21548421))) (.spC (.spT (.lf 26798292 26798292) (.lf 29206243 29370870)) (.spT (.lf 26792970 26792970) (.lf 29206243 29356609))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩) (by decide +kernel) c4_B1b_sub_165_p0 c4_B1b_sub_165_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩) (by decide +kernel) c4_B1b_sub_165_p2 c4_B1b_sub_165_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩) (by decide +kernel) c4_B1b_sub_165_p4 c4_B1b_sub_165_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩) (by decide +kernel) c4_B1b_sub_165_p6 c4_B1b_sub_165_p7)))

private theorem c4_B1b_sub_166_p0 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16300734 16300734) (.lf 21544273 21544273)) (.spT (.lf 16297694 16297694) (.lf 21540256 21540256))) (.spC (.spT (.lf 26787812 26787812) (.lf 29206319 29359165)) (.spT (.lf 26782818 26782818) (.lf 29192065 29344911)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_166_p1 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16294754 16294754) (.lf 21536370 21536370)) (.spT (.lf 16291914 16291914) (.lf 21532616 21532616))) (.spC (.spT (.lf 26777986 26777986) (.lf 29192065 29333197)) (.spT (.lf 26773318 26773318) (.lf 29192065 29333197)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_166_p2 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16289172 16289172) (.lf 21528992 21528992)) (.spT (.lf 16286529 16286529) (.lf 21525499 21525499))) (.spC (.spT (.lf 26768812 26768812) (.lf 29192059 29318927)) (.spT (.lf 26764469 26764469) (.lf 29192059 29318927)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_166_p3 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16283985 16283985) (.lf 21522136 21522136)) (.spT (.lf 16281540 16281540) (.lf 21518904 21518904))) (.spC (.spT (.lf 26760288 26760288) (.lf 29192059 29307218)) (.spT (.lf 26756269 26756269) (.lf 29177812 29292971)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_166_p4 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16279193 16279193) (.lf 21515803 21515803)) (.spT (.lf 16276945 16276945) (.lf 21512832 21512832))) (.spC (.spT (.lf 26752413 26752413) (.lf 29177818 29295517)) (.spT (.lf 26748718 26748718) (.lf 29177818 29281270)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_166_p5 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16274795 16274795) (.lf 21509990 21509990)) (.spT (.lf 16272744 16272744) (.lf 21507279 21507279))) (.spC (.spT (.lf 26745186 26745186) (.lf 29177818 29277176)) (.spT (.lf 26741814 26741814) (.lf 29177818 29277176)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_166_p6 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16270790 16270790) (.lf 21504698 21504698)) (.spT (.lf 16268935 16268935) (.lf 21502246 21502246))) (.spC (.spT (.lf 26738605 26738605) (.lf 29177812 29265461)) (.spT (.lf 26735556 26735556) (.lf 29177812 29265461)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_166_p7 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16267178 16267178) (.lf 21499924 21499924)) (.spT (.lf 16265520 16265520) (.lf 21497731 21497731))) (.spC (.spT (.lf 26732669 26732669) (.lf 29177812 29253758)) (.spT (.lf 26729943 26729943) (.lf 29177812 29253758)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_166 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16300734 16300734) (.lf 21544273 21544273)) (.spT (.lf 16297694 16297694) (.lf 21540256 21540256))) (.spC (.spT (.lf 26787812 26787812) (.lf 29206319 29359165)) (.spT (.lf 26782818 26782818) (.lf 29192065 29344911)))) (.spT (.spC (.spT (.lf 16294754 16294754) (.lf 21536370 21536370)) (.spT (.lf 16291914 16291914) (.lf 21532616 21532616))) (.spC (.spT (.lf 26777986 26777986) (.lf 29192065 29333197)) (.spT (.lf 26773318 26773318) (.lf 29192065 29333197))))) (.spC (.spT (.spC (.spT (.lf 16289172 16289172) (.lf 21528992 21528992)) (.spT (.lf 16286529 16286529) (.lf 21525499 21525499))) (.spC (.spT (.lf 26768812 26768812) (.lf 29192059 29318927)) (.spT (.lf 26764469 26764469) (.lf 29192059 29318927)))) (.spT (.spC (.spT (.lf 16283985 16283985) (.lf 21522136 21522136)) (.spT (.lf 16281540 16281540) (.lf 21518904 21518904))) (.spC (.spT (.lf 26760288 26760288) (.lf 29192059 29307218)) (.spT (.lf 26756269 26756269) (.lf 29177812 29292971)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16279193 16279193) (.lf 21515803 21515803)) (.spT (.lf 16276945 16276945) (.lf 21512832 21512832))) (.spC (.spT (.lf 26752413 26752413) (.lf 29177818 29295517)) (.spT (.lf 26748718 26748718) (.lf 29177818 29281270)))) (.spT (.spC (.spT (.lf 16274795 16274795) (.lf 21509990 21509990)) (.spT (.lf 16272744 16272744) (.lf 21507279 21507279))) (.spC (.spT (.lf 26745186 26745186) (.lf 29177818 29277176)) (.spT (.lf 26741814 26741814) (.lf 29177818 29277176))))) (.spC (.spT (.spC (.spT (.lf 16270790 16270790) (.lf 21504698 21504698)) (.spT (.lf 16268935 16268935) (.lf 21502246 21502246))) (.spC (.spT (.lf 26738605 26738605) (.lf 29177812 29265461)) (.spT (.lf 26735556 26735556) (.lf 29177812 29265461)))) (.spT (.spC (.spT (.lf 16267178 16267178) (.lf 21499924 21499924)) (.spT (.lf 16265520 16265520) (.lf 21497731 21497731))) (.spC (.spT (.lf 26732669 26732669) (.lf 29177812 29253758)) (.spT (.lf 26729943 26729943) (.lf 29177812 29253758))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩) (by decide +kernel) c4_B1b_sub_166_p0 c4_B1b_sub_166_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩) (by decide +kernel) c4_B1b_sub_166_p2 c4_B1b_sub_166_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩) (by decide +kernel) c4_B1b_sub_166_p4 c4_B1b_sub_166_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩) (by decide +kernel) c4_B1b_sub_166_p6 c4_B1b_sub_166_p7)))

private theorem c4_B1b_sub_167_p0 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16263959 16263959) (.lf 21495668 21495668)) (.spT (.lf 16262495 16262495) (.lf 21493734 21493734))) (.spC (.spT (.lf 26727378 26727378) (.lf 29177805 29253738)) (.spT (.lf 26724973 26724973) (.lf 29177805 29239498)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_167_p1 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16261130 16261130) (.lf 21491930 21491930)) (.spT (.lf 16259863 16259863) (.lf 21490255 21490255))) (.spC (.spT (.lf 26722730 26722730) (.lf 29177805 29242030)) (.spT (.lf 26720647 26720647) (.lf 29177805 29227790)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_167_p2 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16258693 16258693) (.lf 21488709 21488709)) (.spT (.lf 16257621 16257621) (.lf 21487292 21487292))) (.spC (.spT (.lf 26718724 26718724) (.lf 29177812 29230341)) (.spT (.lf 26716962 26716962) (.lf 29177812 29230341)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_167_p3 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16256646 16256646) (.lf 21486004 21486004)) (.spT (.lf 16255769 16255769) (.lf 21484845 21484845))) (.spC (.spT (.lf 26715361 26715361) (.lf 29177805 29216087)) (.spT (.lf 26713920 26713920) (.lf 29177805 29216087)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_167_p4 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16254990 16254990) (.lf 21483814 21483814)) (.spT (.lf 16254308 16254308) (.lf 21482913 21482913))) (.spC (.spT (.lf 26712639 26712639) (.lf 29177818 29218633)) (.spT (.lf 26711518 26711518) (.lf 29177818 29204386)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_167_p5 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16253723 16253723) (.lf 21482141 21482141)) (.spT (.lf 16253236 16253236) (.lf 21481497 21481497))) (.spC (.spT (.lf 26710558 26710558) (.lf 29177818 29206925)) (.spT (.lf 26709757 26709757) (.lf 29177818 29206925)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_167_p6 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16252847 16252847) (.lf 21480982 21480982)) (.spT (.lf 16252555 16252555) (.lf 21480596 21480596))) (.spC (.spT (.lf 26709117 26709117) (.lf 29177818 29192678)) (.spT (.lf 26708637 26708637) (.lf 29177818 29192678)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_167_p7 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16252360 16252360) (.lf 21480338 21480338)) (.spT (.lf 16252262 16252262) (.lf 21480210 21480210))) (.spC (.spT (.lf 26708317 26708317) (.lf 29192065 29195216)) (.spT (.lf 26708157 26708157) (.lf 29192065 29195216)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_167 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16263959 16263959) (.lf 21495668 21495668)) (.spT (.lf 16262495 16262495) (.lf 21493734 21493734))) (.spC (.spT (.lf 26727378 26727378) (.lf 29177805 29253738)) (.spT (.lf 26724973 26724973) (.lf 29177805 29239498)))) (.spT (.spC (.spT (.lf 16261130 16261130) (.lf 21491930 21491930)) (.spT (.lf 16259863 16259863) (.lf 21490255 21490255))) (.spC (.spT (.lf 26722730 26722730) (.lf 29177805 29242030)) (.spT (.lf 26720647 26720647) (.lf 29177805 29227790))))) (.spC (.spT (.spC (.spT (.lf 16258693 16258693) (.lf 21488709 21488709)) (.spT (.lf 16257621 16257621) (.lf 21487292 21487292))) (.spC (.spT (.lf 26718724 26718724) (.lf 29177812 29230341)) (.spT (.lf 26716962 26716962) (.lf 29177812 29230341)))) (.spT (.spC (.spT (.lf 16256646 16256646) (.lf 21486004 21486004)) (.spT (.lf 16255769 16255769) (.lf 21484845 21484845))) (.spC (.spT (.lf 26715361 26715361) (.lf 29177805 29216087)) (.spT (.lf 26713920 26713920) (.lf 29177805 29216087)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16254990 16254990) (.lf 21483814 21483814)) (.spT (.lf 16254308 16254308) (.lf 21482913 21482913))) (.spC (.spT (.lf 26712639 26712639) (.lf 29177818 29218633)) (.spT (.lf 26711518 26711518) (.lf 29177818 29204386)))) (.spT (.spC (.spT (.lf 16253723 16253723) (.lf 21482141 21482141)) (.spT (.lf 16253236 16253236) (.lf 21481497 21481497))) (.spC (.spT (.lf 26710558 26710558) (.lf 29177818 29206925)) (.spT (.lf 26709757 26709757) (.lf 29177818 29206925))))) (.spC (.spT (.spC (.spT (.lf 16252847 16252847) (.lf 21480982 21480982)) (.spT (.lf 16252555 16252555) (.lf 21480596 21480596))) (.spC (.spT (.lf 26709117 26709117) (.lf 29177818 29192678)) (.spT (.lf 26708637 26708637) (.lf 29177818 29192678)))) (.spT (.spC (.spT (.lf 16252360 16252360) (.lf 21480338 21480338)) (.spT (.lf 16252262 16252262) (.lf 21480210 21480210))) (.spC (.spT (.lf 26708317 26708317) (.lf 29192065 29195216)) (.spT (.lf 26708157 26708157) (.lf 29192065 29195216))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩) (by decide +kernel) c4_B1b_sub_167_p0 c4_B1b_sub_167_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩) (by decide +kernel) c4_B1b_sub_167_p2 c4_B1b_sub_167_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩) (by decide +kernel) c4_B1b_sub_167_p4 c4_B1b_sub_167_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩) (by decide +kernel) c4_B1b_sub_167_p6 c4_B1b_sub_167_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16362987 16362987) (.lf 21626551 21626551)) (.spT (.lf 16358338 16358338) (.lf 21620407 21620407))) (.spC (.spT (.lf 26890116 26890116) (.lf 29277617 29500948)) (.spT (.lf 26882476 26882476) (.lf 29263328 29486659)))) (.spT (.spC (.spT (.lf 16353791 16353791) (.lf 21614398 21614398)) (.spT (.lf 16349346 16349346) (.lf 21608523 21608523))) (.spC (.spT (.lf 26875004 26875004) (.lf 29263321 29474893)) (.spT (.lf 26867699 26867699) (.lf 29263321 29474893))))) (.spC (.spT (.spC (.spT (.lf 16345003 16345003) (.lf 21602782 21602782)) (.spT (.lf 16340760 16340760) (.lf 21597175 21597175))) (.spC (.spT (.lf 26860561 26860561) (.lf 29249039 29463156)) (.spT (.lf 26853590 26853590) (.lf 29249039 29448875)))) (.spT (.spC (.spT (.lf 16336619 16336619) (.lf 21591702 21591702)) (.spT (.lf 16332579 16332579) (.lf 21586362 21586362))) (.spC (.spT (.lf 26846785 26846785) (.lf 29234765 29434584)) (.spT (.lf 26840145 26840145) (.lf 29234765 29434584)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16328640 16328640) (.lf 21581156 21581156)) (.spT (.lf 16324801 16324801) (.lf 21576082 21576082))) (.spC (.spT (.lf 26833672 26833672) (.lf 29234772 29422855)) (.spT (.lf 26827363 26827363) (.lf 29220504 29408587)))) (.spT (.spC (.spT (.lf 16321063 16321063) (.lf 21571141 21571141)) (.spT (.lf 16317425 16317425) (.lf 21566333 21566333))) (.spC (.spT (.lf 26821220 26821220) (.lf 29220504 29396861)) (.spT (.lf 26815241 26815241) (.lf 29220504 29396861))))) (.spC (.spT (.spC (.spT (.lf 16313887 16313887) (.lf 21561657 21561657)) (.spT (.lf 16310449 16310449) (.lf 21557113 21557113))) (.spC (.spT (.lf 26809427 26809427) (.lf 29220504 29382590)) (.spT (.lf 26803778 26803778) (.lf 29206243 29368329)))) (.spT (.spC (.spT (.lf 16307111 16307111) (.lf 21552701 21552701)) (.spT (.lf 16303873 16303873) (.lf 21548421 21548421))) (.spC (.spT (.lf 26798292 26798292) (.lf 29206243 29370870)) (.spT (.lf 26792970 26792970) (.lf 29206243 29356609))))))) = true) ∧
    (evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16300734 16300734) (.lf 21544273 21544273)) (.spT (.lf 16297694 16297694) (.lf 21540256 21540256))) (.spC (.spT (.lf 26787812 26787812) (.lf 29206319 29359165)) (.spT (.lf 26782818 26782818) (.lf 29192065 29344911)))) (.spT (.spC (.spT (.lf 16294754 16294754) (.lf 21536370 21536370)) (.spT (.lf 16291914 16291914) (.lf 21532616 21532616))) (.spC (.spT (.lf 26777986 26777986) (.lf 29192065 29333197)) (.spT (.lf 26773318 26773318) (.lf 29192065 29333197))))) (.spC (.spT (.spC (.spT (.lf 16289172 16289172) (.lf 21528992 21528992)) (.spT (.lf 16286529 16286529) (.lf 21525499 21525499))) (.spC (.spT (.lf 26768812 26768812) (.lf 29192059 29318927)) (.spT (.lf 26764469 26764469) (.lf 29192059 29318927)))) (.spT (.spC (.spT (.lf 16283985 16283985) (.lf 21522136 21522136)) (.spT (.lf 16281540 16281540) (.lf 21518904 21518904))) (.spC (.spT (.lf 26760288 26760288) (.lf 29192059 29307218)) (.spT (.lf 26756269 26756269) (.lf 29177812 29292971)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16279193 16279193) (.lf 21515803 21515803)) (.spT (.lf 16276945 16276945) (.lf 21512832 21512832))) (.spC (.spT (.lf 26752413 26752413) (.lf 29177818 29295517)) (.spT (.lf 26748718 26748718) (.lf 29177818 29281270)))) (.spT (.spC (.spT (.lf 16274795 16274795) (.lf 21509990 21509990)) (.spT (.lf 16272744 16272744) (.lf 21507279 21507279))) (.spC (.spT (.lf 26745186 26745186) (.lf 29177818 29277176)) (.spT (.lf 26741814 26741814) (.lf 29177818 29277176))))) (.spC (.spT (.spC (.spT (.lf 16270790 16270790) (.lf 21504698 21504698)) (.spT (.lf 16268935 16268935) (.lf 21502246 21502246))) (.spC (.spT (.lf 26738605 26738605) (.lf 29177812 29265461)) (.spT (.lf 26735556 26735556) (.lf 29177812 29265461)))) (.spT (.spC (.spT (.lf 16267178 16267178) (.lf 21499924 21499924)) (.spT (.lf 16265520 16265520) (.lf 21497731 21497731))) (.spC (.spT (.lf 26732669 26732669) (.lf 29177812 29253758)) (.spT (.lf 26729943 26729943) (.lf 29177812 29253758))))))) = true) ∧
    (evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16263959 16263959) (.lf 21495668 21495668)) (.spT (.lf 16262495 16262495) (.lf 21493734 21493734))) (.spC (.spT (.lf 26727378 26727378) (.lf 29177805 29253738)) (.spT (.lf 26724973 26724973) (.lf 29177805 29239498)))) (.spT (.spC (.spT (.lf 16261130 16261130) (.lf 21491930 21491930)) (.spT (.lf 16259863 16259863) (.lf 21490255 21490255))) (.spC (.spT (.lf 26722730 26722730) (.lf 29177805 29242030)) (.spT (.lf 26720647 26720647) (.lf 29177805 29227790))))) (.spC (.spT (.spC (.spT (.lf 16258693 16258693) (.lf 21488709 21488709)) (.spT (.lf 16257621 16257621) (.lf 21487292 21487292))) (.spC (.spT (.lf 26718724 26718724) (.lf 29177812 29230341)) (.spT (.lf 26716962 26716962) (.lf 29177812 29230341)))) (.spT (.spC (.spT (.lf 16256646 16256646) (.lf 21486004 21486004)) (.spT (.lf 16255769 16255769) (.lf 21484845 21484845))) (.spC (.spT (.lf 26715361 26715361) (.lf 29177805 29216087)) (.spT (.lf 26713920 26713920) (.lf 29177805 29216087)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16254990 16254990) (.lf 21483814 21483814)) (.spT (.lf 16254308 16254308) (.lf 21482913 21482913))) (.spC (.spT (.lf 26712639 26712639) (.lf 29177818 29218633)) (.spT (.lf 26711518 26711518) (.lf 29177818 29204386)))) (.spT (.spC (.spT (.lf 16253723 16253723) (.lf 21482141 21482141)) (.spT (.lf 16253236 16253236) (.lf 21481497 21481497))) (.spC (.spT (.lf 26710558 26710558) (.lf 29177818 29206925)) (.spT (.lf 26709757 26709757) (.lf 29177818 29206925))))) (.spC (.spT (.spC (.spT (.lf 16252847 16252847) (.lf 21480982 21480982)) (.spT (.lf 16252555 16252555) (.lf 21480596 21480596))) (.spC (.spT (.lf 26709117 26709117) (.lf 29177818 29192678)) (.spT (.lf 26708637 26708637) (.lf 29177818 29192678)))) (.spT (.spC (.spT (.lf 16252360 16252360) (.lf 21480338 21480338)) (.spT (.lf 16252262 16252262) (.lf 21480210 21480210))) (.spC (.spT (.lf 26708317 26708317) (.lf 29192065 29195216)) (.spT (.lf 26708157 26708157) (.lf 29192065 29195216))))))) = true) :=
  ⟨c4_B1b_sub_165, c4_B1b_sub_166, c4_B1b_sub_167⟩
