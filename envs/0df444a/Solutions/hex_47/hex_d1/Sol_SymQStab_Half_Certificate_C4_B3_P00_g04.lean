-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P00_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:28:35.208061+00:00
-- url     : https://prove2.me/submissions/b3392954-a8fc-4120-8e38-91e49047ca2e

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

private theorem c4_B3_sub_17_p0 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9883550 12588112) (.lf 11934853 15198861)) (.spT (.lf 9864227 12552383) (.lf 11911520 15158028))) (.lf 20077658 25599200)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_17_p1 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9841358 12522433) (.lf 11883904 15122037)) (.spT (.lf 9822193 12469615) (.lf 11860761 15087322))) (.lf 20081259 25576072)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_17_p2 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9775160 12416065) (.lf 11831872 15050506)) (.spT (.lf 9746577 12377640) (.lf 11797276 15004378))) (.lf 20012822 25480446)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_17_p3 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9704572 12350770) (.lf 11774268 14972384)) (.spT (.lf 9680868 12316910) (.lf 11745508 14932121))) (.lf 19964034 25405658)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_17_p4 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9662042 12288272) (.lf 11722667 14898397)) (.spT (.lf 9643152 12258997) (.lf 11699748 14864019))) (.lf 19886255 25308212)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_17_p5 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9619632 12227905) (.lf 11671212 14826573)) (.spT (.lf 9545910 12155790) (.lf 11636919 14792279))) (.lf 19837752 25233860)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_17_p6 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9533466 12132787) (.lf 11621749 14765839)) (.spT (.lf 9514972 12104078) (.lf 11599204 14732022))) (.lf 19892984 25269950)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_17_p7 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9485508 12072745) (.lf 11563286 14692552)) (.spT (.lf 9471518 12042499) (.lf 11546231 14658442))) (.lf 19854168 25198309)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_17_p8 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9445795 12010462) (.lf 11514873 14619301)) (.spT (.lf 9427400 11981906) (.lf 11492449 14585664))) (.lf 19786813 25112199)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_17_p9 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9413592 11915140) (.lf 11475617 14559911)) (.spT (.lf 9395242 11886741) (.lf 11453248 14526357))) (.lf 19738576 25038414)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_17_p10 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9376838 11902256) (.lf 11430812 14492050)) (.spT (.lf 9349394 11820707) (.lf 11397356 14447442))) (.lf 19680691 24962128)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_17_p11 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9335739 11762732) (.lf 11380710 14430086)) (.spT (.lf 9312935 11730329) (.lf 11352911 14391168))) (.lf 19623145 25007360)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_17_p12 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9255067 11717610) (.lf 11336350 14374567)) (.spT (.lf 9236955 11678441) (.lf 11314166 14330198))) (.lf 19575347 24941536)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_17_p13 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9214726 11659060) (.lf 11286937 14304436)) (.spT (.lf 9196850 11631349) (.lf 11265042 14271593))) (.lf 19527626 24868245)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_17_p14 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9178879 11610290) (.lf 11243029 14245375)) (.spT (.lf 9139140 11560744) (.lf 11221198 14212629))) (.lf 19590734 24800137)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_17_p15 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9121307 11532564) (.lf 11199303 14179274)) (.spT (.lf 9081730 11510478) (.lf 11177514 14152039))) (.lf 19552509 24729783)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_17 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9883550 12588112) (.lf 11934853 15198861)) (.spT (.lf 9864227 12552383) (.lf 11911520 15158028))) (.lf 20077658 25599200)) (.spT (.spC (.spT (.lf 9841358 12522433) (.lf 11883904 15122037)) (.spT (.lf 9822193 12469615) (.lf 11860761 15087322))) (.lf 20081259 25576072))) (.spC (.spT (.spC (.spT (.lf 9775160 12416065) (.lf 11831872 15050506)) (.spT (.lf 9746577 12377640) (.lf 11797276 15004378))) (.lf 20012822 25480446)) (.spT (.spC (.spT (.lf 9704572 12350770) (.lf 11774268 14972384)) (.spT (.lf 9680868 12316910) (.lf 11745508 14932121))) (.lf 19964034 25405658)))) (.spC (.spC (.spT (.spC (.spT (.lf 9662042 12288272) (.lf 11722667 14898397)) (.spT (.lf 9643152 12258997) (.lf 11699748 14864019))) (.lf 19886255 25308212)) (.spT (.spC (.spT (.lf 9619632 12227905) (.lf 11671212 14826573)) (.spT (.lf 9545910 12155790) (.lf 11636919 14792279))) (.lf 19837752 25233860))) (.spC (.spT (.spC (.spT (.lf 9533466 12132787) (.lf 11621749 14765839)) (.spT (.lf 9514972 12104078) (.lf 11599204 14732022))) (.lf 19892984 25269950)) (.spT (.spC (.spT (.lf 9485508 12072745) (.lf 11563286 14692552)) (.spT (.lf 9471518 12042499) (.lf 11546231 14658442))) (.lf 19854168 25198309))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9445795 12010462) (.lf 11514873 14619301)) (.spT (.lf 9427400 11981906) (.lf 11492449 14585664))) (.lf 19786813 25112199)) (.spT (.spC (.spT (.lf 9413592 11915140) (.lf 11475617 14559911)) (.spT (.lf 9395242 11886741) (.lf 11453248 14526357))) (.lf 19738576 25038414))) (.spC (.spT (.spC (.spT (.lf 9376838 11902256) (.lf 11430812 14492050)) (.spT (.lf 9349394 11820707) (.lf 11397356 14447442))) (.lf 19680691 24962128)) (.spT (.spC (.spT (.lf 9335739 11762732) (.lf 11380710 14430086)) (.spT (.lf 9312935 11730329) (.lf 11352911 14391168))) (.lf 19623145 25007360)))) (.spC (.spC (.spT (.spC (.spT (.lf 9255067 11717610) (.lf 11336350 14374567)) (.spT (.lf 9236955 11678441) (.lf 11314166 14330198))) (.lf 19575347 24941536)) (.spT (.spC (.spT (.lf 9214726 11659060) (.lf 11286937 14304436)) (.spT (.lf 9196850 11631349) (.lf 11265042 14271593))) (.lf 19527626 24868245))) (.spC (.spT (.spC (.spT (.lf 9178879 11610290) (.lf 11243029 14245375)) (.spT (.lf 9139140 11560744) (.lf 11221198 14212629))) (.lf 19590734 24800137)) (.spT (.spC (.spT (.lf 9121307 11532564) (.lf 11199303 14179274)) (.spT (.lf 9081730 11510478) (.lf 11177514 14152039))) (.lf 19552509 24729783)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩) (by decide +kernel) c4_B3_sub_17_p0 c4_B3_sub_17_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩) (by decide +kernel) c4_B3_sub_17_p2 c4_B3_sub_17_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩) (by decide +kernel) c4_B3_sub_17_p4 c4_B3_sub_17_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩) (by decide +kernel) c4_B3_sub_17_p6 c4_B3_sub_17_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩) (by decide +kernel) c4_B3_sub_17_p8 c4_B3_sub_17_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩) (by decide +kernel) c4_B3_sub_17_p10 c4_B3_sub_17_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩) (by decide +kernel) c4_B3_sub_17_p12 c4_B3_sub_17_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩) (by decide +kernel) c4_B3_sub_17_p14 c4_B3_sub_17_p15))))

private theorem c4_B3_sub_18_p0 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 35564629 46617197) (.lf 35564629 46617197)) (.spC (.lf 35082163 45859036) (.lf 35082163 45859036))) (.spC (.spC (.lf 34639748 45177783) (.lf 34639748 45177783)) (.spC (.lf 34235785 44538176) (.lf 34235785 44538176)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_18_p1 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 33911354 43984942) (.lf 33911354 43984942)) (.spC (.lf 33614754 43523563) (.lf 33614754 43523563))) (.spC (.spC (.lf 33353152 43098205) (.lf 33353152 43098205)) (.spC (.lf 33093595 42708869) (.lf 33061277 42611915)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_18_p2 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 32912896 42375919) (.spC (.lf 32848613 42279495) (.lf 32848613 42279495))) (.spC (.spC (.lf 32752751 42119663) (.lf 32752751 42119663)) (.spC (.lf 32656889 41959893) (.lf 32656889 41959893)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_18_p3 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 32592855 41831826) (.lf 32592855 41831826)) (.spC (.lf 32513438 41704758) (.spT (.lf 32585190 32585190) (.lf 32497562 41673007)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_18_p4 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32531569 32531569) (.lf 32465819 41609612)) (.spT (.lf 32479258 32479258) (.lf 32434145 41546264))) (.spC (.spT (.lf 32428219 32428219) (.lf 32386665 41482978)) (.spT (.lf 32378417 32378417) (.lf 32355052 41419754)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_18_p5 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32329816 32329816) (.lf 32324662 41358283)) (.spT (.lf 32282383 32282383) (.lf 32293111 41310955))) (.spC (.spT (.lf 32236087 32236087) (.lf 32261590 41247929)) (.spT (.lf 32190895 32190895) (.lf 32230100 41200694)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_18_p6 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32146779 32146779) (.lf 32198640 41137836)) (.spT (.lf 32103710 32103710) (.lf 32167212 41090693))) (.spC (.spT (.lf 32061658 32061658) (.lf 32151520 41043604)) (.spT (.lf 32020599 32020599) (.lf 32120138 40996530)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_18_p7 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31980505 31980505) (.lf 32104492 40949432)) (.spT (.lf 31941351 31941351) (.lf 32073155 40902427))) (.spC (.spT (.lf 31903114 31903114) (.lf 32041864 40855491)) (.spT (.lf 31865769 31865769) (.lf 32026219 40808554)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_18_p8 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31829295 31829295) (.lf 32010528 40777202)) (.spT (.lf 31793669 31793669) (.lf 31979283 40730335))) (.spC (.spT (.lf 31758870 31758870) (.lf 31963683 40683536)) (.spT (.lf 31724877 31724877) (.lf 31948083 40652337)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_18 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 35564629 46617197) (.lf 35564629 46617197)) (.spC (.lf 35082163 45859036) (.lf 35082163 45859036))) (.spC (.spC (.lf 34639748 45177783) (.lf 34639748 45177783)) (.spC (.lf 34235785 44538176) (.lf 34235785 44538176)))) (.spC (.spC (.spC (.lf 33911354 43984942) (.lf 33911354 43984942)) (.spC (.lf 33614754 43523563) (.lf 33614754 43523563))) (.spC (.spC (.lf 33353152 43098205) (.lf 33353152 43098205)) (.spC (.lf 33093595 42708869) (.lf 33061277 42611915))))) (.spC (.spC (.spC (.spC (.lf 32912896 42375919) (.spC (.lf 32848613 42279495) (.lf 32848613 42279495))) (.spC (.spC (.lf 32752751 42119663) (.lf 32752751 42119663)) (.spC (.lf 32656889 41959893) (.lf 32656889 41959893)))) (.spC (.spC (.spC (.lf 32592855 41831826) (.lf 32592855 41831826)) (.spC (.lf 32513438 41704758) (.spT (.lf 32585190 32585190) (.lf 32497562 41673007)))) (.spC (.spC (.spT (.lf 32531569 32531569) (.lf 32465819 41609612)) (.spT (.lf 32479258 32479258) (.lf 32434145 41546264))) (.spC (.spT (.lf 32428219 32428219) (.lf 32386665 41482978)) (.spT (.lf 32378417 32378417) (.lf 32355052 41419754)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32329816 32329816) (.lf 32324662 41358283)) (.spT (.lf 32282383 32282383) (.lf 32293111 41310955))) (.spC (.spT (.lf 32236087 32236087) (.lf 32261590 41247929)) (.spT (.lf 32190895 32190895) (.lf 32230100 41200694)))) (.spC (.spC (.spT (.lf 32146779 32146779) (.lf 32198640 41137836)) (.spT (.lf 32103710 32103710) (.lf 32167212 41090693))) (.spC (.spT (.lf 32061658 32061658) (.lf 32151520 41043604)) (.spT (.lf 32020599 32020599) (.lf 32120138 40996530))))) (.spC (.spC (.spC (.spT (.lf 31980505 31980505) (.lf 32104492 40949432)) (.spT (.lf 31941351 31941351) (.lf 32073155 40902427))) (.spC (.spT (.lf 31903114 31903114) (.lf 32041864 40855491)) (.spT (.lf 31865769 31865769) (.lf 32026219 40808554)))) (.spC (.spC (.spT (.lf 31829295 31829295) (.lf 32010528 40777202)) (.spT (.lf 31793669 31793669) (.lf 31979283 40730335))) (.spC (.spT (.lf 31758870 31758870) (.lf 31963683 40683536)) (.spT (.lf 31724877 31724877) (.lf 31948083 40652337)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B3_sub_18_p0 c4_B3_sub_18_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) c4_B3_sub_18_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) c4_B3_sub_18_p3 c4_B3_sub_18_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) c4_B3_sub_18_p5 c4_B3_sub_18_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) c4_B3_sub_18_p7 c4_B3_sub_18_p8))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9883550 12588112) (.lf 11934853 15198861)) (.spT (.lf 9864227 12552383) (.lf 11911520 15158028))) (.lf 20077658 25599200)) (.spT (.spC (.spT (.lf 9841358 12522433) (.lf 11883904 15122037)) (.spT (.lf 9822193 12469615) (.lf 11860761 15087322))) (.lf 20081259 25576072))) (.spC (.spT (.spC (.spT (.lf 9775160 12416065) (.lf 11831872 15050506)) (.spT (.lf 9746577 12377640) (.lf 11797276 15004378))) (.lf 20012822 25480446)) (.spT (.spC (.spT (.lf 9704572 12350770) (.lf 11774268 14972384)) (.spT (.lf 9680868 12316910) (.lf 11745508 14932121))) (.lf 19964034 25405658)))) (.spC (.spC (.spT (.spC (.spT (.lf 9662042 12288272) (.lf 11722667 14898397)) (.spT (.lf 9643152 12258997) (.lf 11699748 14864019))) (.lf 19886255 25308212)) (.spT (.spC (.spT (.lf 9619632 12227905) (.lf 11671212 14826573)) (.spT (.lf 9545910 12155790) (.lf 11636919 14792279))) (.lf 19837752 25233860))) (.spC (.spT (.spC (.spT (.lf 9533466 12132787) (.lf 11621749 14765839)) (.spT (.lf 9514972 12104078) (.lf 11599204 14732022))) (.lf 19892984 25269950)) (.spT (.spC (.spT (.lf 9485508 12072745) (.lf 11563286 14692552)) (.spT (.lf 9471518 12042499) (.lf 11546231 14658442))) (.lf 19854168 25198309))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9445795 12010462) (.lf 11514873 14619301)) (.spT (.lf 9427400 11981906) (.lf 11492449 14585664))) (.lf 19786813 25112199)) (.spT (.spC (.spT (.lf 9413592 11915140) (.lf 11475617 14559911)) (.spT (.lf 9395242 11886741) (.lf 11453248 14526357))) (.lf 19738576 25038414))) (.spC (.spT (.spC (.spT (.lf 9376838 11902256) (.lf 11430812 14492050)) (.spT (.lf 9349394 11820707) (.lf 11397356 14447442))) (.lf 19680691 24962128)) (.spT (.spC (.spT (.lf 9335739 11762732) (.lf 11380710 14430086)) (.spT (.lf 9312935 11730329) (.lf 11352911 14391168))) (.lf 19623145 25007360)))) (.spC (.spC (.spT (.spC (.spT (.lf 9255067 11717610) (.lf 11336350 14374567)) (.spT (.lf 9236955 11678441) (.lf 11314166 14330198))) (.lf 19575347 24941536)) (.spT (.spC (.spT (.lf 9214726 11659060) (.lf 11286937 14304436)) (.spT (.lf 9196850 11631349) (.lf 11265042 14271593))) (.lf 19527626 24868245))) (.spC (.spT (.spC (.spT (.lf 9178879 11610290) (.lf 11243029 14245375)) (.spT (.lf 9139140 11560744) (.lf 11221198 14212629))) (.lf 19590734 24800137)) (.spT (.spC (.spT (.lf 9121307 11532564) (.lf 11199303 14179274)) (.spT (.lf 9081730 11510478) (.lf 11177514 14152039))) (.lf 19552509 24729783)))))) = true) ∧
    (evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 35564629 46617197) (.lf 35564629 46617197)) (.spC (.lf 35082163 45859036) (.lf 35082163 45859036))) (.spC (.spC (.lf 34639748 45177783) (.lf 34639748 45177783)) (.spC (.lf 34235785 44538176) (.lf 34235785 44538176)))) (.spC (.spC (.spC (.lf 33911354 43984942) (.lf 33911354 43984942)) (.spC (.lf 33614754 43523563) (.lf 33614754 43523563))) (.spC (.spC (.lf 33353152 43098205) (.lf 33353152 43098205)) (.spC (.lf 33093595 42708869) (.lf 33061277 42611915))))) (.spC (.spC (.spC (.spC (.lf 32912896 42375919) (.spC (.lf 32848613 42279495) (.lf 32848613 42279495))) (.spC (.spC (.lf 32752751 42119663) (.lf 32752751 42119663)) (.spC (.lf 32656889 41959893) (.lf 32656889 41959893)))) (.spC (.spC (.spC (.lf 32592855 41831826) (.lf 32592855 41831826)) (.spC (.lf 32513438 41704758) (.spT (.lf 32585190 32585190) (.lf 32497562 41673007)))) (.spC (.spC (.spT (.lf 32531569 32531569) (.lf 32465819 41609612)) (.spT (.lf 32479258 32479258) (.lf 32434145 41546264))) (.spC (.spT (.lf 32428219 32428219) (.lf 32386665 41482978)) (.spT (.lf 32378417 32378417) (.lf 32355052 41419754)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32329816 32329816) (.lf 32324662 41358283)) (.spT (.lf 32282383 32282383) (.lf 32293111 41310955))) (.spC (.spT (.lf 32236087 32236087) (.lf 32261590 41247929)) (.spT (.lf 32190895 32190895) (.lf 32230100 41200694)))) (.spC (.spC (.spT (.lf 32146779 32146779) (.lf 32198640 41137836)) (.spT (.lf 32103710 32103710) (.lf 32167212 41090693))) (.spC (.spT (.lf 32061658 32061658) (.lf 32151520 41043604)) (.spT (.lf 32020599 32020599) (.lf 32120138 40996530))))) (.spC (.spC (.spC (.spT (.lf 31980505 31980505) (.lf 32104492 40949432)) (.spT (.lf 31941351 31941351) (.lf 32073155 40902427))) (.spC (.spT (.lf 31903114 31903114) (.lf 32041864 40855491)) (.spT (.lf 31865769 31865769) (.lf 32026219 40808554)))) (.spC (.spC (.spT (.lf 31829295 31829295) (.lf 32010528 40777202)) (.spT (.lf 31793669 31793669) (.lf 31979283 40730335))) (.spC (.spT (.lf 31758870 31758870) (.lf 31963683 40683536)) (.spT (.lf 31724877 31724877) (.lf 31948083 40652337)))))))) = true) :=
  ⟨c4_B3_sub_17, c4_B3_sub_18⟩
