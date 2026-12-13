-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P03_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:46:20.724679+00:00
-- url     : https://prove2.me/submissions/07bf3f95-568f-44eb-aa96-e098563937da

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
import Definitions.hex_b9.hex_4d.Def_YuHalf_Cert_Data_C4_B12_Base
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

private theorem c4_B12_sub_100_p0 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16118414 18267180) (.lf 18713443 21191155)) (.spT (.lf 16118414 18248958) (.lf 18713443 21172934))) (.lf 29107694 32927964)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_100_p1 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16112273 18219612) (.lf 18706313 21142473)) (.spT (.lf 16096508 18185865) (.lf 18688009 21105866))) (.lf 29000240 32855159)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_100_p2 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16102674 18172247) (.lf 18695168 21093367)) (.spT (.lf 16086994 18138684) (.lf 18676964 21056959))) (.lf 29079268 32782306)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_100_p3 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16079143 18109486) (.lf 18667849 21026338)) (.spT (.lf 16079143 18091291) (.lf 18667849 21008143))) (.lf 28971919 32616415)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_100_p4 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16080850 18065447) (.lf 18669831 20982608)) (.spT (.lf 16080850 18038045) (.lf 18669831 20955206))) (.lf 28943681 32541122)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_100_p5 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16065115 18010135) (.lf 18651563 20924442)) (.spT (.lf 16065115 17991867) (.lf 18651563 20906174))) (.lf 28943681 32482956)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_100_p6 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16065162 18000755) (.lf 18651616 20878641)) (.spT (.lf 16065162 17973380) (.lf 18651616 20851266))) (.lf 28961932 32407629)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_100_p7 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16056559 17950769) (.lf 18641629 20827114)) (.spT (.lf 16085110 17924867) (.lf 18632526 20799807))) (.lf 28915444 32337897)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_100_p8 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16048742 17897106) (.lf 18632553 20772051)) (.spT (.lf 16048742 17878911) (.lf 18632553 20753855))) (.lf 28994297 32277230)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_100_p9 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16047785 17848513) (.lf 18631442 20723287)) (.spT (.lf 16047785 17830372) (.lf 18631442 20705145))) (.lf 28980146 32204754)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_100_p10 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16068498 17811375) (.lf 18613282 20683347)) (.spT (.lf 16068498 17811446) (.lf 18613282 20647063))) (.lf 28980118 32146661)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_100_p11 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16024323 17757562) (.lf 18604203 20628133)) (.spT (.lf 16060659 17766700) (.lf 18604203 20600934))) (.lf 28873142 31993016)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_100_p12 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16068467 17746006) (.lf 18613247 20581618)) (.spT (.lf 16068467 17727882) (.lf 18613247 20563494))) (.lf 28859051 31920656)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_100_p13 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16052821 17690771) (.lf 18595123 20523622)) (.spT (.lf 16052821 17672647) (.lf 18595123 20505498))) (.lf 28951845 31862659)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_100_p14 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16024292 17652384) (.lf 18604167 20486612)) (.spT (.lf 16024292 17634269) (.lf 18604167 20468497))) (.lf 28937722 31802004)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_100_p15 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16044990 17615290) (.lf 18586052 20446759)) (.spT (.lf 16044990 17579060) (.lf 18586052 20410529))) (.lf 28937722 31744035)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_100 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16118414 18267180) (.lf 18713443 21191155)) (.spT (.lf 16118414 18248958) (.lf 18713443 21172934))) (.lf 29107694 32927964)) (.spT (.spC (.spT (.lf 16112273 18219612) (.lf 18706313 21142473)) (.spT (.lf 16096508 18185865) (.lf 18688009 21105866))) (.lf 29000240 32855159))) (.spC (.spT (.spC (.spT (.lf 16102674 18172247) (.lf 18695168 21093367)) (.spT (.lf 16086994 18138684) (.lf 18676964 21056959))) (.lf 29079268 32782306)) (.spT (.spC (.spT (.lf 16079143 18109486) (.lf 18667849 21026338)) (.spT (.lf 16079143 18091291) (.lf 18667849 21008143))) (.lf 28971919 32616415)))) (.spC (.spC (.spT (.spC (.spT (.lf 16080850 18065447) (.lf 18669831 20982608)) (.spT (.lf 16080850 18038045) (.lf 18669831 20955206))) (.lf 28943681 32541122)) (.spT (.spC (.spT (.lf 16065115 18010135) (.lf 18651563 20924442)) (.spT (.lf 16065115 17991867) (.lf 18651563 20906174))) (.lf 28943681 32482956))) (.spC (.spT (.spC (.spT (.lf 16065162 18000755) (.lf 18651616 20878641)) (.spT (.lf 16065162 17973380) (.lf 18651616 20851266))) (.lf 28961932 32407629)) (.spT (.spC (.spT (.lf 16056559 17950769) (.lf 18641629 20827114)) (.spT (.lf 16085110 17924867) (.lf 18632526 20799807))) (.lf 28915444 32337897))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16048742 17897106) (.lf 18632553 20772051)) (.spT (.lf 16048742 17878911) (.lf 18632553 20753855))) (.lf 28994297 32277230)) (.spT (.spC (.spT (.lf 16047785 17848513) (.lf 18631442 20723287)) (.spT (.lf 16047785 17830372) (.lf 18631442 20705145))) (.lf 28980146 32204754))) (.spC (.spT (.spC (.spT (.lf 16068498 17811375) (.lf 18613282 20683347)) (.spT (.lf 16068498 17811446) (.lf 18613282 20647063))) (.lf 28980118 32146661)) (.spT (.spC (.spT (.lf 16024323 17757562) (.lf 18604203 20628133)) (.spT (.lf 16060659 17766700) (.lf 18604203 20600934))) (.lf 28873142 31993016)))) (.spC (.spC (.spT (.spC (.spT (.lf 16068467 17746006) (.lf 18613247 20581618)) (.spT (.lf 16068467 17727882) (.lf 18613247 20563494))) (.lf 28859051 31920656)) (.spT (.spC (.spT (.lf 16052821 17690771) (.lf 18595123 20523622)) (.spT (.lf 16052821 17672647) (.lf 18595123 20505498))) (.lf 28951845 31862659))) (.spC (.spT (.spC (.spT (.lf 16024292 17652384) (.lf 18604167 20486612)) (.spT (.lf 16024292 17634269) (.lf 18604167 20468497))) (.lf 28937722 31802004)) (.spT (.spC (.spT (.lf 16044990 17615290) (.lf 18586052 20446759)) (.spT (.lf 16044990 17579060) (.lf 18586052 20410529))) (.lf 28937722 31744035)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩) (by decide +kernel) c4_B12_sub_100_p0 c4_B12_sub_100_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩) (by decide +kernel) c4_B12_sub_100_p2 c4_B12_sub_100_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩) (by decide +kernel) c4_B12_sub_100_p4 c4_B12_sub_100_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩) (by decide +kernel) c4_B12_sub_100_p6 c4_B12_sub_100_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩) (by decide +kernel) c4_B12_sub_100_p8 c4_B12_sub_100_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩) (by decide +kernel) c4_B12_sub_100_p10 c4_B12_sub_100_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩) (by decide +kernel) c4_B12_sub_100_p12 c4_B12_sub_100_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩) (by decide +kernel) c4_B12_sub_100_p14 c4_B12_sub_100_p15))))

private theorem c4_B12_sub_101_p0 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15980184 17559179) (.lf 18595123 20392030)) (.spT (.lf 16045006 17542452) (.lf 18586070 20373923))) (.lf 28923655 31683814)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_101_p1 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16037190 17515585) (.lf 18577017 20345678)) (.spT (.lf 16008705 17505153) (.lf 18586070 20336624))) (.lf 28923655 31637462)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_101_p2 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15972381 17477120) (.lf 18586043 20308587)) (.spT (.lf 15972381 17459022) (.lf 18586043 20290490))) (.lf 28909532 31576761)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_101_p3 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16029360 17440034) (.lf 18567946 20268745)) (.spT (.lf 15972381 17419180) (.lf 18586043 20250647))) (.lf 28909532 31518821)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_101_p4 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15974084 17399149) (.lf 18588025 20230918)) (.spT (.lf 16030992 17438082) (.lf 18569837 20194542))) (.lf 28816859 31368151)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_101_p5 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16030992 17428129) (.lf 18569837 20184589)) (.spT (.lf 16030992 17409941) (.lf 18569837 20166401))) (.lf 28816859 31321822)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_101_p6 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16030992 17388456) (.lf 18569837 20144916)) (.spT (.lf 16030992 17370268) (.lf 18569837 20126728))) (.lf 28816859 31263961)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_101_p7 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16030270 17342250) (.lf 18569000 20098586)) (.spT (.lf 16030270 17324108) (.lf 18569000 20080444))) (.lf 28816859 31217632)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_101_p8 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16038116 17303802) (.lf 18578089 20061487)) (.spT (.lf 16038116 17285659) (.lf 18578089 20043344))) (.lf 28816887 31171472)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_101_p9 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16038116 17264033) (.lf 18578089 20021718)) (.spT (.lf 16038116 17245890) (.lf 18578089 20003575))) (.lf 28816887 31113560)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_101_p10 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16038116 17227793) (.lf 18578089 19985478)) (.spT (.lf 16038116 17209650) (.lf 18578089 19967335))) (.lf 28863216 31020946)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_101_p11 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16038116 17190535) (.lf 18578089 19948220)) (.spT (.lf 16038116 17172392) (.lf 18578089 19930077))) (.lf 28863216 30974617)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_101_p12 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16038116 17153344) (.lf 18578089 19911029)) (.spT (.lf 16038116 17135202) (.lf 18578089 19892887))) (.lf 28816887 30882026)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_101_p13 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15974099 17124608) (.lf 18588043 19883770)) (.spT (.lf 15974099 17097326) (.lf 18588043 19856488))) (.lf 28816887 30835697)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_101_p14 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15966261 17076965) (.lf 18578922 19834774)) (.spT (.lf 15966261 17058768) (.lf 18578922 19816577))) (.lf 28830957 30792048)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_101_p15 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16038835 17048810) (.lf 18578922 19806619)) (.spT (.lf 15981899 17027912) (.lf 18597119 19788422))) (.lf 28830957 30745696)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_101 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15980184 17559179) (.lf 18595123 20392030)) (.spT (.lf 16045006 17542452) (.lf 18586070 20373923))) (.lf 28923655 31683814)) (.spT (.spC (.spT (.lf 16037190 17515585) (.lf 18577017 20345678)) (.spT (.lf 16008705 17505153) (.lf 18586070 20336624))) (.lf 28923655 31637462))) (.spC (.spT (.spC (.spT (.lf 15972381 17477120) (.lf 18586043 20308587)) (.spT (.lf 15972381 17459022) (.lf 18586043 20290490))) (.lf 28909532 31576761)) (.spT (.spC (.spT (.lf 16029360 17440034) (.lf 18567946 20268745)) (.spT (.lf 15972381 17419180) (.lf 18586043 20250647))) (.lf 28909532 31518821)))) (.spC (.spC (.spT (.spC (.spT (.lf 15974084 17399149) (.lf 18588025 20230918)) (.spT (.lf 16030992 17438082) (.lf 18569837 20194542))) (.lf 28816859 31368151)) (.spT (.spC (.spT (.lf 16030992 17428129) (.lf 18569837 20184589)) (.spT (.lf 16030992 17409941) (.lf 18569837 20166401))) (.lf 28816859 31321822))) (.spC (.spT (.spC (.spT (.lf 16030992 17388456) (.lf 18569837 20144916)) (.spT (.lf 16030992 17370268) (.lf 18569837 20126728))) (.lf 28816859 31263961)) (.spT (.spC (.spT (.lf 16030270 17342250) (.lf 18569000 20098586)) (.spT (.lf 16030270 17324108) (.lf 18569000 20080444))) (.lf 28816859 31217632))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16038116 17303802) (.lf 18578089 20061487)) (.spT (.lf 16038116 17285659) (.lf 18578089 20043344))) (.lf 28816887 31171472)) (.spT (.spC (.spT (.lf 16038116 17264033) (.lf 18578089 20021718)) (.spT (.lf 16038116 17245890) (.lf 18578089 20003575))) (.lf 28816887 31113560))) (.spC (.spT (.spC (.spT (.lf 16038116 17227793) (.lf 18578089 19985478)) (.spT (.lf 16038116 17209650) (.lf 18578089 19967335))) (.lf 28863216 31020946)) (.spT (.spC (.spT (.lf 16038116 17190535) (.lf 18578089 19948220)) (.spT (.lf 16038116 17172392) (.lf 18578089 19930077))) (.lf 28863216 30974617)))) (.spC (.spC (.spT (.spC (.spT (.lf 16038116 17153344) (.lf 18578089 19911029)) (.spT (.lf 16038116 17135202) (.lf 18578089 19892887))) (.lf 28816887 30882026)) (.spT (.spC (.spT (.lf 15974099 17124608) (.lf 18588043 19883770)) (.spT (.lf 15974099 17097326) (.lf 18588043 19856488))) (.lf 28816887 30835697))) (.spC (.spT (.spC (.spT (.lf 15966261 17076965) (.lf 18578922 19834774)) (.spT (.lf 15966261 17058768) (.lf 18578922 19816577))) (.lf 28830957 30792048)) (.spT (.spC (.spT (.lf 16038835 17048810) (.lf 18578922 19806619)) (.spT (.lf 15981899 17027912) (.lf 18597119 19788422))) (.lf 28830957 30745696)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩) (by decide +kernel) c4_B12_sub_101_p0 c4_B12_sub_101_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩) (by decide +kernel) c4_B12_sub_101_p2 c4_B12_sub_101_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩) (by decide +kernel) c4_B12_sub_101_p4 c4_B12_sub_101_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩) (by decide +kernel) c4_B12_sub_101_p6 c4_B12_sub_101_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩) (by decide +kernel) c4_B12_sub_101_p8 c4_B12_sub_101_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩) (by decide +kernel) c4_B12_sub_101_p10 c4_B12_sub_101_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩) (by decide +kernel) c4_B12_sub_101_p12 c4_B12_sub_101_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩) (by decide +kernel) c4_B12_sub_101_p14 c4_B12_sub_101_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16118414 18267180) (.lf 18713443 21191155)) (.spT (.lf 16118414 18248958) (.lf 18713443 21172934))) (.lf 29107694 32927964)) (.spT (.spC (.spT (.lf 16112273 18219612) (.lf 18706313 21142473)) (.spT (.lf 16096508 18185865) (.lf 18688009 21105866))) (.lf 29000240 32855159))) (.spC (.spT (.spC (.spT (.lf 16102674 18172247) (.lf 18695168 21093367)) (.spT (.lf 16086994 18138684) (.lf 18676964 21056959))) (.lf 29079268 32782306)) (.spT (.spC (.spT (.lf 16079143 18109486) (.lf 18667849 21026338)) (.spT (.lf 16079143 18091291) (.lf 18667849 21008143))) (.lf 28971919 32616415)))) (.spC (.spC (.spT (.spC (.spT (.lf 16080850 18065447) (.lf 18669831 20982608)) (.spT (.lf 16080850 18038045) (.lf 18669831 20955206))) (.lf 28943681 32541122)) (.spT (.spC (.spT (.lf 16065115 18010135) (.lf 18651563 20924442)) (.spT (.lf 16065115 17991867) (.lf 18651563 20906174))) (.lf 28943681 32482956))) (.spC (.spT (.spC (.spT (.lf 16065162 18000755) (.lf 18651616 20878641)) (.spT (.lf 16065162 17973380) (.lf 18651616 20851266))) (.lf 28961932 32407629)) (.spT (.spC (.spT (.lf 16056559 17950769) (.lf 18641629 20827114)) (.spT (.lf 16085110 17924867) (.lf 18632526 20799807))) (.lf 28915444 32337897))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16048742 17897106) (.lf 18632553 20772051)) (.spT (.lf 16048742 17878911) (.lf 18632553 20753855))) (.lf 28994297 32277230)) (.spT (.spC (.spT (.lf 16047785 17848513) (.lf 18631442 20723287)) (.spT (.lf 16047785 17830372) (.lf 18631442 20705145))) (.lf 28980146 32204754))) (.spC (.spT (.spC (.spT (.lf 16068498 17811375) (.lf 18613282 20683347)) (.spT (.lf 16068498 17811446) (.lf 18613282 20647063))) (.lf 28980118 32146661)) (.spT (.spC (.spT (.lf 16024323 17757562) (.lf 18604203 20628133)) (.spT (.lf 16060659 17766700) (.lf 18604203 20600934))) (.lf 28873142 31993016)))) (.spC (.spC (.spT (.spC (.spT (.lf 16068467 17746006) (.lf 18613247 20581618)) (.spT (.lf 16068467 17727882) (.lf 18613247 20563494))) (.lf 28859051 31920656)) (.spT (.spC (.spT (.lf 16052821 17690771) (.lf 18595123 20523622)) (.spT (.lf 16052821 17672647) (.lf 18595123 20505498))) (.lf 28951845 31862659))) (.spC (.spT (.spC (.spT (.lf 16024292 17652384) (.lf 18604167 20486612)) (.spT (.lf 16024292 17634269) (.lf 18604167 20468497))) (.lf 28937722 31802004)) (.spT (.spC (.spT (.lf 16044990 17615290) (.lf 18586052 20446759)) (.spT (.lf 16044990 17579060) (.lf 18586052 20410529))) (.lf 28937722 31744035)))))) = true) ∧
    (evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15980184 17559179) (.lf 18595123 20392030)) (.spT (.lf 16045006 17542452) (.lf 18586070 20373923))) (.lf 28923655 31683814)) (.spT (.spC (.spT (.lf 16037190 17515585) (.lf 18577017 20345678)) (.spT (.lf 16008705 17505153) (.lf 18586070 20336624))) (.lf 28923655 31637462))) (.spC (.spT (.spC (.spT (.lf 15972381 17477120) (.lf 18586043 20308587)) (.spT (.lf 15972381 17459022) (.lf 18586043 20290490))) (.lf 28909532 31576761)) (.spT (.spC (.spT (.lf 16029360 17440034) (.lf 18567946 20268745)) (.spT (.lf 15972381 17419180) (.lf 18586043 20250647))) (.lf 28909532 31518821)))) (.spC (.spC (.spT (.spC (.spT (.lf 15974084 17399149) (.lf 18588025 20230918)) (.spT (.lf 16030992 17438082) (.lf 18569837 20194542))) (.lf 28816859 31368151)) (.spT (.spC (.spT (.lf 16030992 17428129) (.lf 18569837 20184589)) (.spT (.lf 16030992 17409941) (.lf 18569837 20166401))) (.lf 28816859 31321822))) (.spC (.spT (.spC (.spT (.lf 16030992 17388456) (.lf 18569837 20144916)) (.spT (.lf 16030992 17370268) (.lf 18569837 20126728))) (.lf 28816859 31263961)) (.spT (.spC (.spT (.lf 16030270 17342250) (.lf 18569000 20098586)) (.spT (.lf 16030270 17324108) (.lf 18569000 20080444))) (.lf 28816859 31217632))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16038116 17303802) (.lf 18578089 20061487)) (.spT (.lf 16038116 17285659) (.lf 18578089 20043344))) (.lf 28816887 31171472)) (.spT (.spC (.spT (.lf 16038116 17264033) (.lf 18578089 20021718)) (.spT (.lf 16038116 17245890) (.lf 18578089 20003575))) (.lf 28816887 31113560))) (.spC (.spT (.spC (.spT (.lf 16038116 17227793) (.lf 18578089 19985478)) (.spT (.lf 16038116 17209650) (.lf 18578089 19967335))) (.lf 28863216 31020946)) (.spT (.spC (.spT (.lf 16038116 17190535) (.lf 18578089 19948220)) (.spT (.lf 16038116 17172392) (.lf 18578089 19930077))) (.lf 28863216 30974617)))) (.spC (.spC (.spT (.spC (.spT (.lf 16038116 17153344) (.lf 18578089 19911029)) (.spT (.lf 16038116 17135202) (.lf 18578089 19892887))) (.lf 28816887 30882026)) (.spT (.spC (.spT (.lf 15974099 17124608) (.lf 18588043 19883770)) (.spT (.lf 15974099 17097326) (.lf 18588043 19856488))) (.lf 28816887 30835697))) (.spC (.spT (.spC (.spT (.lf 15966261 17076965) (.lf 18578922 19834774)) (.spT (.lf 15966261 17058768) (.lf 18578922 19816577))) (.lf 28830957 30792048)) (.spT (.spC (.spT (.lf 16038835 17048810) (.lf 18578922 19806619)) (.spT (.lf 15981899 17027912) (.lf 18597119 19788422))) (.lf 28830957 30745696)))))) = true) :=
  ⟨c4_B12_sub_100, c4_B12_sub_101⟩
