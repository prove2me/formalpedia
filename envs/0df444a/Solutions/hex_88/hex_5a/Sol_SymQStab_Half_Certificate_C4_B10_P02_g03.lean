-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B10_P02_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:22:03.526385+00:00
-- url     : https://prove2.me/submissions/38ede829-50a0-4533-b259-61f962e1ec95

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

private theorem c4_B10_sub_72_p0 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13771082 18289532) (.lf 16097703 21370733)) (.spT (.lf 13764381 18251864) (.lf 16089870 21331566))) (.lf 25441722 33678638)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_72_p1 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13750946 18201106) (.lf 16074165 21277802)) (.spT (.lf 13737556 18157147) (.lf 16058513 21230847))) (.lf 25416889 33581519)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_72_p2 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13661477 18116503) (.lf 16042835 21187202)) (.spT (.lf 13710768 18080405) (.lf 16027199 21148111))) (.lf 25392074 33494542)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_72_p3 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13697391 18041622) (.lf 16011562 21106335)) (.spT (.lf 13621531 17935222) (.lf 15995926 21059426))) (.lf 25392074 33413676)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_72_p4 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13615645 17893541) (.lf 15989014 21016395)) (.spT (.lf 13615645 17862614) (.lf 15989014 20985469))) (.lf 25528900 33327046)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_72_p5 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13582673 17823328) (.lf 15950295 20938620)) (.spT (.lf 13582673 17776961) (.lf 15950295 20892253))) (.lf 25516435 33243260)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_72_p6 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13576051 17747185) (.lf 15942518 20860958)) (.spT (.lf 13549741 17691427) (.lf 15911622 20799166))) (.lf 25503994 33159599)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_72_p7 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13543125 17656246) (.lf 15903853 20762467)) (.spT (.lf 13543125 17625364) (.lf 15903853 20731586))) (.lf 25491541 33085983)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_72_p8 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13536534 17580406) (.lf 15896114 20685116)) (.spT (.lf 13523392 17552554) (.lf 15880681 20654249))) (.lf 25479136 33163895)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_72_p9 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13503653 17513493) (.lf 15857501 20610661)) (.spT (.lf 13497085 17476435) (.lf 15849788 20572097))) (.lf 25466695 33090273)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_72_p10 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13477375 17448942) (.lf 15826642 20540083)) (.spT (.lf 13477375 17402665) (.lf 15826642 20493806))) (.lf 25466683 33019689)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_72_p11 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13470797 17371034) (.lf 15818918 20460666)) (.spT (.lf 13457668 17343209) (.lf 15803500 20429830))) (.lf 25454254 32865587)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_72_p12 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13457681 17305982) (.lf 15803515 20392606)) (.spT (.lf 13444551 17270448) (.lf 15788097 20354061))) (.lf 25454279 32805248)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_72_p13 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13376344 17234667) (.lf 15780388 20316774)) (.spT (.lf 13369810 17197628) (.lf 15772679 20278229))) (.lf 25454279 32744835)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_72_p14 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13363282 17116358) (.lf 15764977 20257037)) (.spT (.lf 13350219 17073196) (.lf 15749567 20210805))) (.lf 25441850 32671324)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_72_p15 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13347086 17040645) (.lf 15745871 20177517)) (.spT (.lf 13334090 17013035) (.lf 15730540 20146854))) (.lf 25522362 32691422)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_72 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13771082 18289532) (.lf 16097703 21370733)) (.spT (.lf 13764381 18251864) (.lf 16089870 21331566))) (.lf 25441722 33678638)) (.spT (.spC (.spT (.lf 13750946 18201106) (.lf 16074165 21277802)) (.spT (.lf 13737556 18157147) (.lf 16058513 21230847))) (.lf 25416889 33581519))) (.spC (.spT (.spC (.spT (.lf 13661477 18116503) (.lf 16042835 21187202)) (.spT (.lf 13710768 18080405) (.lf 16027199 21148111))) (.lf 25392074 33494542)) (.spT (.spC (.spT (.lf 13697391 18041622) (.lf 16011562 21106335)) (.spT (.lf 13621531 17935222) (.lf 15995926 21059426))) (.lf 25392074 33413676)))) (.spC (.spC (.spT (.spC (.spT (.lf 13615645 17893541) (.lf 15989014 21016395)) (.spT (.lf 13615645 17862614) (.lf 15989014 20985469))) (.lf 25528900 33327046)) (.spT (.spC (.spT (.lf 13582673 17823328) (.lf 15950295 20938620)) (.spT (.lf 13582673 17776961) (.lf 15950295 20892253))) (.lf 25516435 33243260))) (.spC (.spT (.spC (.spT (.lf 13576051 17747185) (.lf 15942518 20860958)) (.spT (.lf 13549741 17691427) (.lf 15911622 20799166))) (.lf 25503994 33159599)) (.spT (.spC (.spT (.lf 13543125 17656246) (.lf 15903853 20762467)) (.spT (.lf 13543125 17625364) (.lf 15903853 20731586))) (.lf 25491541 33085983))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13536534 17580406) (.lf 15896114 20685116)) (.spT (.lf 13523392 17552554) (.lf 15880681 20654249))) (.lf 25479136 33163895)) (.spT (.spC (.spT (.lf 13503653 17513493) (.lf 15857501 20610661)) (.spT (.lf 13497085 17476435) (.lf 15849788 20572097))) (.lf 25466695 33090273))) (.spC (.spT (.spC (.spT (.lf 13477375 17448942) (.lf 15826642 20540083)) (.spT (.lf 13477375 17402665) (.lf 15826642 20493806))) (.lf 25466683 33019689)) (.spT (.spC (.spT (.lf 13470797 17371034) (.lf 15818918 20460666)) (.spT (.lf 13457668 17343209) (.lf 15803500 20429830))) (.lf 25454254 32865587)))) (.spC (.spC (.spT (.spC (.spT (.lf 13457681 17305982) (.lf 15803515 20392606)) (.spT (.lf 13444551 17270448) (.lf 15788097 20354061))) (.lf 25454279 32805248)) (.spT (.spC (.spT (.lf 13376344 17234667) (.lf 15780388 20316774)) (.spT (.lf 13369810 17197628) (.lf 15772679 20278229))) (.lf 25454279 32744835))) (.spC (.spT (.spC (.spT (.lf 13363282 17116358) (.lf 15764977 20257037)) (.spT (.lf 13350219 17073196) (.lf 15749567 20210805))) (.lf 25441850 32671324)) (.spT (.spC (.spT (.lf 13347086 17040645) (.lf 15745871 20177517)) (.spT (.lf 13334090 17013035) (.lf 15730540 20146854))) (.lf 25522362 32691422)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) c4_B10_sub_72_p0 c4_B10_sub_72_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) c4_B10_sub_72_p2 c4_B10_sub_72_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) c4_B10_sub_72_p4 c4_B10_sub_72_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) c4_B10_sub_72_p6 c4_B10_sub_72_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) c4_B10_sub_72_p8 c4_B10_sub_72_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) c4_B10_sub_72_p10 c4_B10_sub_72_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) c4_B10_sub_72_p12 c4_B10_sub_72_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) c4_B10_sub_72_p14 c4_B10_sub_72_p15))))

private theorem c4_B10_sub_73_p0 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 38886048 53710961) (.lf 38886048 53710961)) (.spC (.lf 38905035 53464126) (.lf 38905035 53464126))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_73_p1 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 38942964 53236324) (.spT (.lf 34548317 47110485) (.lf 38961979 53198294))) (.spC (.spT (.lf 34565203 46993298) (.lf 38981022 53084083)) (.spT (.lf 34429745 46742764) (.lf 39000065 52988868)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_73_p2 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34463187 46794706) (.lf 39037947 52894385)) (.spT (.lf 34480023 46677301) (.lf 39057018 52779960))) (.spC (.spT (.lf 34513695 46595133) (.lf 39095159 52703751)) (.spT (.lf 34530548 46496703) (.lf 39114249 52608304)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_73_p3 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34547400 46398123) (.lf 39133338 52512707)) (.spT (.lf 34598056 46312651) (.lf 39190718 52436200))) (.spC (.spT (.lf 34614942 46233080) (.lf 39209845 52359619)) (.spT (.lf 34665697 46147440) (.lf 39267338 52282962)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_73_p4 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34682624 46066044) (.lf 39286513 52204562)) (.spT (.lf 34733479 45980237) (.lf 39344117 52127755))) (.spC (.spT (.lf 34690496 45839650) (.lf 39382558 52070094)) (.spT (.lf 34741337 45830594) (.lf 39440276 51993137)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_73_p5 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34775297 45766834) (.lf 39478829 51935401)) (.spT (.lf 34809257 45702979) (.lf 39517383 51877571))) (.spC (.spT (.lf 34843217 45639125) (.lf 39555936 51819740)) (.spT (.lf 34833928 45569042) (.lf 39633270 51761740)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_73_p6 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34867012 45505355) (.lf 39670911 51703935)) (.spT (.lf 34918111 45457511) (.lf 39729051 51665175))) (.spC (.spT (.lf 34969311 45390183) (.lf 39787305 51606950)) (.spT (.lf 35020561 45342198) (.lf 39845616 51568076)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_73_p7 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35072120 45293977) (.lf 39904279 51529021)) (.spT (.lf 35123546 45226324) (.lf 39962790 51470510))) (.spC (.spT (.lf 35175013 45178139) (.lf 40021348 51431474)) (.spT (.lf 35226564 45129872) (.lf 40080002 51392372)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_73 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 38886048 53710961) (.lf 38886048 53710961)) (.spC (.lf 38905035 53464126) (.lf 38905035 53464126))) (.spC (.spC (.lf 38942964 53236324) (.spT (.lf 34548317 47110485) (.lf 38961979 53198294))) (.spC (.spT (.lf 34565203 46993298) (.lf 38981022 53084083)) (.spT (.lf 34429745 46742764) (.lf 39000065 52988868))))) (.spC (.spC (.spC (.spT (.lf 34463187 46794706) (.lf 39037947 52894385)) (.spT (.lf 34480023 46677301) (.lf 39057018 52779960))) (.spC (.spT (.lf 34513695 46595133) (.lf 39095159 52703751)) (.spT (.lf 34530548 46496703) (.lf 39114249 52608304)))) (.spC (.spC (.spT (.lf 34547400 46398123) (.lf 39133338 52512707)) (.spT (.lf 34598056 46312651) (.lf 39190718 52436200))) (.spC (.spT (.lf 34614942 46233080) (.lf 39209845 52359619)) (.spT (.lf 34665697 46147440) (.lf 39267338 52282962)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34682624 46066044) (.lf 39286513 52204562)) (.spT (.lf 34733479 45980237) (.lf 39344117 52127755))) (.spC (.spT (.lf 34690496 45839650) (.lf 39382558 52070094)) (.spT (.lf 34741337 45830594) (.lf 39440276 51993137)))) (.spC (.spC (.spT (.lf 34775297 45766834) (.lf 39478829 51935401)) (.spT (.lf 34809257 45702979) (.lf 39517383 51877571))) (.spC (.spT (.lf 34843217 45639125) (.lf 39555936 51819740)) (.spT (.lf 34833928 45569042) (.lf 39633270 51761740))))) (.spC (.spC (.spC (.spT (.lf 34867012 45505355) (.lf 39670911 51703935)) (.spT (.lf 34918111 45457511) (.lf 39729051 51665175))) (.spC (.spT (.lf 34969311 45390183) (.lf 39787305 51606950)) (.spT (.lf 35020561 45342198) (.lf 39845616 51568076)))) (.spC (.spC (.spT (.lf 35072120 45293977) (.lf 39904279 51529021)) (.spT (.lf 35123546 45226324) (.lf 39962790 51470510))) (.spC (.spT (.lf 35175013 45178139) (.lf 40021348 51431474)) (.spT (.lf 35226564 45129872) (.lf 40080002 51392372))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) c4_B10_sub_73_p0 c4_B10_sub_73_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B10_sub_73_p2 c4_B10_sub_73_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B10_sub_73_p4 c4_B10_sub_73_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B10_sub_73_p6 c4_B10_sub_73_p7)))

private theorem c4_B10_sub_74_p0 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56490689 78250691) (.lf 65437178 90520162)) (.spT (.lf 56656513 77990576) (.lf 65629263 90296062))) (.spC (.spT (.lf 56822607 77762164) (.lf 65821662 90103726)) (.spT (.lf 56961470 77506808) (.lf 65982517 89878530)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_74_p1 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57155992 77432632) (.lf 66207846 89717291)) (.spT (.lf 57323605 77234808) (.lf 66402004 89555493))) (.spC (.spT (.lf 57547966 77089000) (.lf 66661897 89457906)) (.spT (.lf 57745048 77014218) (.lf 66890191 89294839)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_74_p2 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57969087 76864978) (.lf 67149712 89193245)) (.spT (.lf 58167514 76724270) (.lf 67379564 89094737))) (.spC (.spT (.lf 58395178 76609923) (.lf 67643283 89028807)) (.spT (.lf 58680868 76516072) (.lf 67974218 88995714)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_74_p3 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58614190 76407272) (.lf 68205603 88929395)) (.spT (.lf 58872402 76552941) (.lf 68506068 88862625))) (.spC (.spT (.lf 59131881 76498358) (.lf 68808007 88862297)) (.spT (.lf 59392374 76443892) (.lf 69111126 88862297)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_74 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 56490689 78250691) (.lf 65437178 90520162)) (.spT (.lf 56656513 77990576) (.lf 65629263 90296062))) (.spC (.spT (.lf 56822607 77762164) (.lf 65821662 90103726)) (.spT (.lf 56961470 77506808) (.lf 65982517 89878530)))) (.spC (.spC (.spT (.lf 57155992 77432632) (.lf 66207846 89717291)) (.spT (.lf 57323605 77234808) (.lf 66402004 89555493))) (.spC (.spT (.lf 57547966 77089000) (.lf 66661897 89457906)) (.spT (.lf 57745048 77014218) (.lf 66890191 89294839))))) (.spC (.spC (.spC (.spT (.lf 57969087 76864978) (.lf 67149712 89193245)) (.spT (.lf 58167514 76724270) (.lf 67379564 89094737))) (.spC (.spT (.lf 58395178 76609923) (.lf 67643283 89028807)) (.spT (.lf 58680868 76516072) (.lf 67974218 88995714)))) (.spC (.spC (.spT (.lf 58614190 76407272) (.lf 68205603 88929395)) (.spT (.lf 58872402 76552941) (.lf 68506068 88862625))) (.spC (.spT (.lf 59131881 76498358) (.lf 68808007 88862297)) (.spT (.lf 59392374 76443892) (.lf 69111126 88862297)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B10_sub_74_p0 c4_B10_sub_74_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B10_sub_74_p2 c4_B10_sub_74_p3))

private theorem c4_B10_sub_75_p0 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 100912851 139961672) (.lf 118503164 164032627)) (.spT (.lf 101704324 139424341) (.lf 119432600 163684088))) (.spC (.spT (.lf 102601749 138857617) (.lf 120486458 163331429)) (.spT (.lf 103133367 138499202) (.lf 121668857 163213189)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_75_p1 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 104518921 138278906) (.lf 122737815 163210025)) (.spT (.lf 105647192 139099467) (.lf 124062757 163330474))) (.spC (.spT (.lf 106192428 138372569) (.lf 125277703 163330236)) (.spT (.lf 107834544 138843668) (.lf 126631392 163576361)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_75 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 100912851 139961672) (.lf 118503164 164032627)) (.spT (.lf 101704324 139424341) (.lf 119432600 163684088))) (.spC (.spT (.lf 102601749 138857617) (.lf 120486458 163331429)) (.spT (.lf 103133367 138499202) (.lf 121668857 163213189)))) (.spC (.spC (.spT (.lf 104518921 138278906) (.lf 122737815 163210025)) (.spT (.lf 105647192 139099467) (.lf 124062757 163330474))) (.spC (.spT (.lf 106192428 138372569) (.lf 125277703 163330236)) (.spT (.lf 107834544 138843668) (.lf 126631392 163576361))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B10_sub_75_p0 c4_B10_sub_75_p1)

theorem c4_B10_sub_76 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 189408342 262014523) (.lf 224483960 310901167)) (.spT (.lf 193147894 261498387) (.lf 228916023 310679564))) (.spC (.spT (.lf 197513934 261964124) (.lf 234090588 311342607)) (.spT (.lf 201807715 262750233) (.lf 239179514 312267867)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_77 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 366989189 507120399) (.lf 366989189 507120399)) (.lf 503760623 700809137)) (.spT (.spC (.lf 382824093 508642724) (.lf 382824093 508642724)) (.lf 527050844 704506214))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_78 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.lf 719135849 991376309) (.lf 719135849 991376309)) (.spC (.lf 982153127 1367590897) (.lf 982153127 1367590897))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13771082 18289532) (.lf 16097703 21370733)) (.spT (.lf 13764381 18251864) (.lf 16089870 21331566))) (.lf 25441722 33678638)) (.spT (.spC (.spT (.lf 13750946 18201106) (.lf 16074165 21277802)) (.spT (.lf 13737556 18157147) (.lf 16058513 21230847))) (.lf 25416889 33581519))) (.spC (.spT (.spC (.spT (.lf 13661477 18116503) (.lf 16042835 21187202)) (.spT (.lf 13710768 18080405) (.lf 16027199 21148111))) (.lf 25392074 33494542)) (.spT (.spC (.spT (.lf 13697391 18041622) (.lf 16011562 21106335)) (.spT (.lf 13621531 17935222) (.lf 15995926 21059426))) (.lf 25392074 33413676)))) (.spC (.spC (.spT (.spC (.spT (.lf 13615645 17893541) (.lf 15989014 21016395)) (.spT (.lf 13615645 17862614) (.lf 15989014 20985469))) (.lf 25528900 33327046)) (.spT (.spC (.spT (.lf 13582673 17823328) (.lf 15950295 20938620)) (.spT (.lf 13582673 17776961) (.lf 15950295 20892253))) (.lf 25516435 33243260))) (.spC (.spT (.spC (.spT (.lf 13576051 17747185) (.lf 15942518 20860958)) (.spT (.lf 13549741 17691427) (.lf 15911622 20799166))) (.lf 25503994 33159599)) (.spT (.spC (.spT (.lf 13543125 17656246) (.lf 15903853 20762467)) (.spT (.lf 13543125 17625364) (.lf 15903853 20731586))) (.lf 25491541 33085983))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13536534 17580406) (.lf 15896114 20685116)) (.spT (.lf 13523392 17552554) (.lf 15880681 20654249))) (.lf 25479136 33163895)) (.spT (.spC (.spT (.lf 13503653 17513493) (.lf 15857501 20610661)) (.spT (.lf 13497085 17476435) (.lf 15849788 20572097))) (.lf 25466695 33090273))) (.spC (.spT (.spC (.spT (.lf 13477375 17448942) (.lf 15826642 20540083)) (.spT (.lf 13477375 17402665) (.lf 15826642 20493806))) (.lf 25466683 33019689)) (.spT (.spC (.spT (.lf 13470797 17371034) (.lf 15818918 20460666)) (.spT (.lf 13457668 17343209) (.lf 15803500 20429830))) (.lf 25454254 32865587)))) (.spC (.spC (.spT (.spC (.spT (.lf 13457681 17305982) (.lf 15803515 20392606)) (.spT (.lf 13444551 17270448) (.lf 15788097 20354061))) (.lf 25454279 32805248)) (.spT (.spC (.spT (.lf 13376344 17234667) (.lf 15780388 20316774)) (.spT (.lf 13369810 17197628) (.lf 15772679 20278229))) (.lf 25454279 32744835))) (.spC (.spT (.spC (.spT (.lf 13363282 17116358) (.lf 15764977 20257037)) (.spT (.lf 13350219 17073196) (.lf 15749567 20210805))) (.lf 25441850 32671324)) (.spT (.spC (.spT (.lf 13347086 17040645) (.lf 15745871 20177517)) (.spT (.lf 13334090 17013035) (.lf 15730540 20146854))) (.lf 25522362 32691422)))))) = true) ∧
    (evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 38886048 53710961) (.lf 38886048 53710961)) (.spC (.lf 38905035 53464126) (.lf 38905035 53464126))) (.spC (.spC (.lf 38942964 53236324) (.spT (.lf 34548317 47110485) (.lf 38961979 53198294))) (.spC (.spT (.lf 34565203 46993298) (.lf 38981022 53084083)) (.spT (.lf 34429745 46742764) (.lf 39000065 52988868))))) (.spC (.spC (.spC (.spT (.lf 34463187 46794706) (.lf 39037947 52894385)) (.spT (.lf 34480023 46677301) (.lf 39057018 52779960))) (.spC (.spT (.lf 34513695 46595133) (.lf 39095159 52703751)) (.spT (.lf 34530548 46496703) (.lf 39114249 52608304)))) (.spC (.spC (.spT (.lf 34547400 46398123) (.lf 39133338 52512707)) (.spT (.lf 34598056 46312651) (.lf 39190718 52436200))) (.spC (.spT (.lf 34614942 46233080) (.lf 39209845 52359619)) (.spT (.lf 34665697 46147440) (.lf 39267338 52282962)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34682624 46066044) (.lf 39286513 52204562)) (.spT (.lf 34733479 45980237) (.lf 39344117 52127755))) (.spC (.spT (.lf 34690496 45839650) (.lf 39382558 52070094)) (.spT (.lf 34741337 45830594) (.lf 39440276 51993137)))) (.spC (.spC (.spT (.lf 34775297 45766834) (.lf 39478829 51935401)) (.spT (.lf 34809257 45702979) (.lf 39517383 51877571))) (.spC (.spT (.lf 34843217 45639125) (.lf 39555936 51819740)) (.spT (.lf 34833928 45569042) (.lf 39633270 51761740))))) (.spC (.spC (.spC (.spT (.lf 34867012 45505355) (.lf 39670911 51703935)) (.spT (.lf 34918111 45457511) (.lf 39729051 51665175))) (.spC (.spT (.lf 34969311 45390183) (.lf 39787305 51606950)) (.spT (.lf 35020561 45342198) (.lf 39845616 51568076)))) (.spC (.spC (.spT (.lf 35072120 45293977) (.lf 39904279 51529021)) (.spT (.lf 35123546 45226324) (.lf 39962790 51470510))) (.spC (.spT (.lf 35175013 45178139) (.lf 40021348 51431474)) (.spT (.lf 35226564 45129872) (.lf 40080002 51392372))))))) = true) ∧
    (evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 56490689 78250691) (.lf 65437178 90520162)) (.spT (.lf 56656513 77990576) (.lf 65629263 90296062))) (.spC (.spT (.lf 56822607 77762164) (.lf 65821662 90103726)) (.spT (.lf 56961470 77506808) (.lf 65982517 89878530)))) (.spC (.spC (.spT (.lf 57155992 77432632) (.lf 66207846 89717291)) (.spT (.lf 57323605 77234808) (.lf 66402004 89555493))) (.spC (.spT (.lf 57547966 77089000) (.lf 66661897 89457906)) (.spT (.lf 57745048 77014218) (.lf 66890191 89294839))))) (.spC (.spC (.spC (.spT (.lf 57969087 76864978) (.lf 67149712 89193245)) (.spT (.lf 58167514 76724270) (.lf 67379564 89094737))) (.spC (.spT (.lf 58395178 76609923) (.lf 67643283 89028807)) (.spT (.lf 58680868 76516072) (.lf 67974218 88995714)))) (.spC (.spC (.spT (.lf 58614190 76407272) (.lf 68205603 88929395)) (.spT (.lf 58872402 76552941) (.lf 68506068 88862625))) (.spC (.spT (.lf 59131881 76498358) (.lf 68808007 88862297)) (.spT (.lf 59392374 76443892) (.lf 69111126 88862297)))))) = true) ∧
    (evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 100912851 139961672) (.lf 118503164 164032627)) (.spT (.lf 101704324 139424341) (.lf 119432600 163684088))) (.spC (.spT (.lf 102601749 138857617) (.lf 120486458 163331429)) (.spT (.lf 103133367 138499202) (.lf 121668857 163213189)))) (.spC (.spC (.spT (.lf 104518921 138278906) (.lf 122737815 163210025)) (.spT (.lf 105647192 139099467) (.lf 124062757 163330474))) (.spC (.spT (.lf 106192428 138372569) (.lf 125277703 163330236)) (.spT (.lf 107834544 138843668) (.lf 126631392 163576361))))) = true) ∧
    (evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 189408342 262014523) (.lf 224483960 310901167)) (.spT (.lf 193147894 261498387) (.lf 228916023 310679564))) (.spC (.spT (.lf 197513934 261964124) (.lf 234090588 311342607)) (.spT (.lf 201807715 262750233) (.lf 239179514 312267867)))) = true) ∧
    (evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 366989189 507120399) (.lf 366989189 507120399)) (.lf 503760623 700809137)) (.spT (.spC (.lf 382824093 508642724) (.lf 382824093 508642724)) (.lf 527050844 704506214))) = true) ∧
    (evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.lf 719135849 991376309) (.lf 719135849 991376309)) (.spC (.lf 982153127 1367590897) (.lf 982153127 1367590897))) = true) :=
  ⟨c4_B10_sub_72, c4_B10_sub_73, c4_B10_sub_74, c4_B10_sub_75, c4_B10_sub_76, c4_B10_sub_77, c4_B10_sub_78⟩
