-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P04_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:15:24.016412+00:00
-- url     : https://prove2.me/submissions/b9619f83-7708-41eb-b094-62f27525f1e7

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_73_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10649014 10649014) (.lf 13295264 13295264)) (.spT (.lf 10631661 10631661) (.lf 13279172 13279172))) (.spC (.spT (.lf 15941514 15941514) (.lf 17223088 17306249)) (.spT (.lf 15926682 15926682) (.lf 17206293 17289454)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_73_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10614390 10614390) (.lf 13263160 13263160)) (.spT (.lf 10597199 10597199) (.lf 13247227 13247227))) (.spC (.spT (.lf 15911929 15911929) (.lf 17197814 17280938)) (.spT (.lf 15897255 15897255) (.lf 17181060 17264184)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_73_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22551289 22551289) (.lf 27845049 27845049)) (.spT (.lf 22528079 22528079) (.lf 27826876 27826876))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_73_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10580089 10580089) (.lf 13231374 13231374)) (.spT (.lf 10563059 10563059) (.lf 13215599 13215599))) (.spC (.spT (.lf 15882658 15882658) (.lf 17162914 17251292)) (.spT (.lf 15868139 15868139) (.lf 17146137 17234515)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_73_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10546107 10546107) (.lf 13199902 13199902)) (.spT (.lf 10529235 10529235) (.lf 13184282 13184282))) (.spC (.spT (.lf 15853696 15853696) (.lf 17137896 17226241)) (.spT (.lf 15839330 15839330) (.lf 17121151 17209496)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_73_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22505170 22505170) (.lf 27808994 27808994)) (.spT (.lf 22482557 22482557) (.lf 27791399 27791399))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_73_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10512440 10512440) (.lf 13168740 13168740)) (.spT (.lf 10495723 10495723) (.lf 13153274 13153274))) (.spC (.spT (.lf 15825040 15825040) (.lf 17112791 17195996)) (.spT (.lf 15810824 15810824) (.lf 17096088 17179292)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_73_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10479083 10479083) (.lf 13137883 13137883)) (.spT (.lf 10462519 10462519) (.lf 13122568 13122568))) (.spC (.spT (.lf 15796684 15796684) (.lf 17087785 17170967)) (.spT (.lf 15782617 15782617) (.lf 17071114 17154296)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_73_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22460236 22460236) (.lf 27774086 27774086)) (.spT (.lf 22438203 22438203) (.lf 27757053 27757053))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_73_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10446031 10446031) (.lf 13107328 13107328)) (.spT (.lf 10429619 10429619) (.lf 13092162 13092162))) (.spC (.spT (.lf 15768624 15768624) (.lf 17054447 17137675)) (.spT (.lf 15754704 15754704) (.lf 17046127 17129356)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_73_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10413282 10413282) (.lf 13077070 13077070)) (.spT (.lf 10397019 10397019) (.lf 13062051 13062051))) (.spC (.spT (.lf 15740857 15740857) (.lf 17029473 17112679)) (.spT (.lf 15727082 15727082) (.lf 17021170 17104376)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_73_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22416454 22416454) (.lf 27740293 27740293)) (.spT (.lf 22394985 22394985) (.lf 27723805 27723805))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_73 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10649014 10649014) (.lf 13295264 13295264)) (.spT (.lf 10631661 10631661) (.lf 13279172 13279172))) (.spC (.spT (.lf 15941514 15941514) (.lf 17223088 17306249)) (.spT (.lf 15926682 15926682) (.lf 17206293 17289454)))) (.spT (.spC (.spT (.lf 10614390 10614390) (.lf 13263160 13263160)) (.spT (.lf 10597199 10597199) (.lf 13247227 13247227))) (.spC (.spT (.lf 15911929 15911929) (.lf 17197814 17280938)) (.spT (.lf 15897255 15897255) (.lf 17181060 17264184))))) (.spC (.spT (.lf 22551289 22551289) (.lf 27845049 27845049)) (.spT (.lf 22528079 22528079) (.lf 27826876 27826876)))) (.spT (.spC (.spT (.spC (.spT (.lf 10580089 10580089) (.lf 13231374 13231374)) (.spT (.lf 10563059 10563059) (.lf 13215599 13215599))) (.spC (.spT (.lf 15882658 15882658) (.lf 17162914 17251292)) (.spT (.lf 15868139 15868139) (.lf 17146137 17234515)))) (.spT (.spC (.spT (.lf 10546107 10546107) (.lf 13199902 13199902)) (.spT (.lf 10529235 10529235) (.lf 13184282 13184282))) (.spC (.spT (.lf 15853696 15853696) (.lf 17137896 17226241)) (.spT (.lf 15839330 15839330) (.lf 17121151 17209496))))) (.spC (.spT (.lf 22505170 22505170) (.lf 27808994 27808994)) (.spT (.lf 22482557 22482557) (.lf 27791399 27791399))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10512440 10512440) (.lf 13168740 13168740)) (.spT (.lf 10495723 10495723) (.lf 13153274 13153274))) (.spC (.spT (.lf 15825040 15825040) (.lf 17112791 17195996)) (.spT (.lf 15810824 15810824) (.lf 17096088 17179292)))) (.spT (.spC (.spT (.lf 10479083 10479083) (.lf 13137883 13137883)) (.spT (.lf 10462519 10462519) (.lf 13122568 13122568))) (.spC (.spT (.lf 15796684 15796684) (.lf 17087785 17170967)) (.spT (.lf 15782617 15782617) (.lf 17071114 17154296))))) (.spC (.spT (.lf 22460236 22460236) (.lf 27774086 27774086)) (.spT (.lf 22438203 22438203) (.lf 27757053 27757053)))) (.spT (.spC (.spT (.spC (.spT (.lf 10446031 10446031) (.lf 13107328 13107328)) (.spT (.lf 10429619 10429619) (.lf 13092162 13092162))) (.spC (.spT (.lf 15768624 15768624) (.lf 17054447 17137675)) (.spT (.lf 15754704 15754704) (.lf 17046127 17129356)))) (.spT (.spC (.spT (.lf 10413282 10413282) (.lf 13077070 13077070)) (.spT (.lf 10397019 10397019) (.lf 13062051 13062051))) (.spC (.spT (.lf 15740857 15740857) (.lf 17029473 17112679)) (.spT (.lf 15727082 15727082) (.lf 17021170 17104376))))) (.spC (.spT (.lf 22416454 22416454) (.lf 27740293 27740293)) (.spT (.lf 22394985 22394985) (.lf 27723805 27723805)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩) (by decide +kernel) c4_B0a_sub_73_p0 c4_B0a_sub_73_p1) c4_B0a_sub_73_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩) (by decide +kernel) c4_B0a_sub_73_p3 c4_B0a_sub_73_p4) c4_B0a_sub_73_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩) (by decide +kernel) c4_B0a_sub_73_p6 c4_B0a_sub_73_p7) c4_B0a_sub_73_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩) (by decide +kernel) c4_B0a_sub_73_p9 c4_B0a_sub_73_p10) c4_B0a_sub_73_p11)))

private theorem c4_B0a_sub_74_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10380830 10380830) (.lf 13047104 13047104)) (.spT (.lf 10364714 10364714) (.lf 13032231 13032231))) (.spC (.spT (.lf 15713379 15713379) (.lf 17007551 17093539)) (.spT (.lf 15699747 15699747) (.lf 16990950 17076938)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_74_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10348672 10348672) (.lf 13017428 13017428)) (.spT (.lf 10332701 10332701) (.lf 13002698 13002698))) (.spC (.spT (.lf 15686185 15686185) (.lf 16974478 17060439)) (.spT (.lf 15672694 15672694) (.lf 16966194 17052155)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_74_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22373793 22373793) (.lf 27707584 27707584)) (.spT (.lf 22352872 22352872) (.lf 27691626 27691626))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_74_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10316803 10316803) (.lf 12988038 12988038)) (.spT (.lf 10300976 10300976) (.lf 12973448 12973448))) (.spC (.spT (.lf 15659272 15659272) (.lf 16955300 17041302)) (.spT (.lf 15645920 15645920) (.lf 16938750 17024752)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_74_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10285220 10285220) (.lf 12958928 12958928)) (.spT (.lf 10269535 10269535) (.lf 12944478 12944478))) (.spC (.spT (.lf 15632636 15632636) (.lf 16930540 17016514)) (.spT (.lf 15619421 15619421) (.lf 16914022 16999997)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_74_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22332221 22332221) (.lf 27675927 27675927)) (.spT (.lf 22311834 22311834) (.lf 27660485 27660485))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_74_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10253920 10253920) (.lf 12930097 12930097)) (.spT (.lf 10238374 10238374) (.lf 12915784 12915784))) (.spC (.spT (.lf 15606273 15606273) (.lf 16903211 16992678)) (.spT (.lf 15593193 15593193) (.lf 16886720 16976187)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_74_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spC (.spT (.spC (.lf 10205373 10260149) (.lf 10219039 10219039)) (.lf 12901539 12901539)) (.spT (.spC (.lf 10211335 10211335) (.lf 10203648 10203648)) (.lf 12887362 12887362))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_74_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15580180 15580180) (.lf 16878475 16966618)) (.spT (.lf 15567234 15567234) (.lf 16862008 16950151))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_74_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22291708 22291708) (.lf 27645295 27645295)) (.spT (.lf 22271841 22271841) (.lf 27630354 27630354))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_74_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spC (.spT (.spC (.lf 10171884 10223777) (.spT (.lf 9517973 9517973) (.lf 10166917 10213843))) (.lf 12873252 12873252)) (.spT (.spC (.lf 10145789 10197682) (.spT (.lf 9502411 9502411) (.lf 10150743 10197682))) (.lf 12859208 12859208))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_74_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15554353 15554353) (.lf 16845533 16941932)) (.spT (.lf 15541538 15541538) (.lf 16837316 16925497))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_74_p12 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423211989534833297358392783798272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.lf 10130915 10182841) (.spT (.lf 9486917 9486917) (.lf 10135862 10182841))) (.lf 12845231 12845231)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_74_p13 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211989534833297358392783798272, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9479195 9479195) (.lf 10125973 10172301)) (.spT (.lf 9471489 9471489) (.lf 10121032 10167359))) (.lf 12831320 12831320)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_74_p14 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15528788 15528788) (.lf 16823854 16911984)) (.spT (.lf 15516103 15516103) (.lf 16815640 16903770))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_74_p15 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22252227 22252227) (.lf 27615659 27615659)) (.spT (.lf 22232865 22232865) (.lf 27601206 27601206))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_74 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10380830 10380830) (.lf 13047104 13047104)) (.spT (.lf 10364714 10364714) (.lf 13032231 13032231))) (.spC (.spT (.lf 15713379 15713379) (.lf 17007551 17093539)) (.spT (.lf 15699747 15699747) (.lf 16990950 17076938)))) (.spT (.spC (.spT (.lf 10348672 10348672) (.lf 13017428 13017428)) (.spT (.lf 10332701 10332701) (.lf 13002698 13002698))) (.spC (.spT (.lf 15686185 15686185) (.lf 16974478 17060439)) (.spT (.lf 15672694 15672694) (.lf 16966194 17052155))))) (.spC (.spT (.lf 22373793 22373793) (.lf 27707584 27707584)) (.spT (.lf 22352872 22352872) (.lf 27691626 27691626)))) (.spT (.spC (.spT (.spC (.spT (.lf 10316803 10316803) (.lf 12988038 12988038)) (.spT (.lf 10300976 10300976) (.lf 12973448 12973448))) (.spC (.spT (.lf 15659272 15659272) (.lf 16955300 17041302)) (.spT (.lf 15645920 15645920) (.lf 16938750 17024752)))) (.spT (.spC (.spT (.lf 10285220 10285220) (.lf 12958928 12958928)) (.spT (.lf 10269535 10269535) (.lf 12944478 12944478))) (.spC (.spT (.lf 15632636 15632636) (.lf 16930540 17016514)) (.spT (.lf 15619421 15619421) (.lf 16914022 16999997))))) (.spC (.spT (.lf 22332221 22332221) (.lf 27675927 27675927)) (.spT (.lf 22311834 22311834) (.lf 27660485 27660485))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10253920 10253920) (.lf 12930097 12930097)) (.spT (.lf 10238374 10238374) (.lf 12915784 12915784))) (.spC (.spT (.lf 15606273 15606273) (.lf 16903211 16992678)) (.spT (.lf 15593193 15593193) (.lf 16886720 16976187)))) (.spT (.spC (.spT (.spC (.lf 10205373 10260149) (.lf 10219039 10219039)) (.lf 12901539 12901539)) (.spT (.spC (.lf 10211335 10211335) (.lf 10203648 10203648)) (.lf 12887362 12887362))) (.spC (.spT (.lf 15580180 15580180) (.lf 16878475 16966618)) (.spT (.lf 15567234 15567234) (.lf 16862008 16950151))))) (.spC (.spT (.lf 22291708 22291708) (.lf 27645295 27645295)) (.spT (.lf 22271841 22271841) (.lf 27630354 27630354)))) (.spT (.spC (.spT (.spC (.spT (.spC (.lf 10171884 10223777) (.spT (.lf 9517973 9517973) (.lf 10166917 10213843))) (.lf 12873252 12873252)) (.spT (.spC (.lf 10145789 10197682) (.spT (.lf 9502411 9502411) (.lf 10150743 10197682))) (.lf 12859208 12859208))) (.spC (.spT (.lf 15554353 15554353) (.lf 16845533 16941932)) (.spT (.lf 15541538 15541538) (.lf 16837316 16925497)))) (.spT (.spC (.spT (.spC (.lf 10130915 10182841) (.spT (.lf 9486917 9486917) (.lf 10135862 10182841))) (.lf 12845231 12845231)) (.spT (.spC (.spT (.lf 9479195 9479195) (.lf 10125973 10172301)) (.spT (.lf 9471489 9471489) (.lf 10121032 10167359))) (.lf 12831320 12831320))) (.spC (.spT (.lf 15528788 15528788) (.lf 16823854 16911984)) (.spT (.lf 15516103 15516103) (.lf 16815640 16903770))))) (.spC (.spT (.lf 22252227 22252227) (.lf 27615659 27615659)) (.spT (.lf 22232865 22232865) (.lf 27601206 27601206)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩) (by decide +kernel) c4_B0a_sub_74_p0 c4_B0a_sub_74_p1) c4_B0a_sub_74_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩) (by decide +kernel) c4_B0a_sub_74_p3 c4_B0a_sub_74_p4) c4_B0a_sub_74_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩) (by decide +kernel) c4_B0a_sub_74_p6 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) c4_B0a_sub_74_p7 c4_B0a_sub_74_p8)) c4_B0a_sub_74_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) c4_B0a_sub_74_p10 c4_B0a_sub_74_p11) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211989534833297358392783798272, 0, true⟩) (by decide +kernel) c4_B0a_sub_74_p12 c4_B0a_sub_74_p13) c4_B0a_sub_74_p14)) c4_B0a_sub_74_p15)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10649014 10649014) (.lf 13295264 13295264)) (.spT (.lf 10631661 10631661) (.lf 13279172 13279172))) (.spC (.spT (.lf 15941514 15941514) (.lf 17223088 17306249)) (.spT (.lf 15926682 15926682) (.lf 17206293 17289454)))) (.spT (.spC (.spT (.lf 10614390 10614390) (.lf 13263160 13263160)) (.spT (.lf 10597199 10597199) (.lf 13247227 13247227))) (.spC (.spT (.lf 15911929 15911929) (.lf 17197814 17280938)) (.spT (.lf 15897255 15897255) (.lf 17181060 17264184))))) (.spC (.spT (.lf 22551289 22551289) (.lf 27845049 27845049)) (.spT (.lf 22528079 22528079) (.lf 27826876 27826876)))) (.spT (.spC (.spT (.spC (.spT (.lf 10580089 10580089) (.lf 13231374 13231374)) (.spT (.lf 10563059 10563059) (.lf 13215599 13215599))) (.spC (.spT (.lf 15882658 15882658) (.lf 17162914 17251292)) (.spT (.lf 15868139 15868139) (.lf 17146137 17234515)))) (.spT (.spC (.spT (.lf 10546107 10546107) (.lf 13199902 13199902)) (.spT (.lf 10529235 10529235) (.lf 13184282 13184282))) (.spC (.spT (.lf 15853696 15853696) (.lf 17137896 17226241)) (.spT (.lf 15839330 15839330) (.lf 17121151 17209496))))) (.spC (.spT (.lf 22505170 22505170) (.lf 27808994 27808994)) (.spT (.lf 22482557 22482557) (.lf 27791399 27791399))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10512440 10512440) (.lf 13168740 13168740)) (.spT (.lf 10495723 10495723) (.lf 13153274 13153274))) (.spC (.spT (.lf 15825040 15825040) (.lf 17112791 17195996)) (.spT (.lf 15810824 15810824) (.lf 17096088 17179292)))) (.spT (.spC (.spT (.lf 10479083 10479083) (.lf 13137883 13137883)) (.spT (.lf 10462519 10462519) (.lf 13122568 13122568))) (.spC (.spT (.lf 15796684 15796684) (.lf 17087785 17170967)) (.spT (.lf 15782617 15782617) (.lf 17071114 17154296))))) (.spC (.spT (.lf 22460236 22460236) (.lf 27774086 27774086)) (.spT (.lf 22438203 22438203) (.lf 27757053 27757053)))) (.spT (.spC (.spT (.spC (.spT (.lf 10446031 10446031) (.lf 13107328 13107328)) (.spT (.lf 10429619 10429619) (.lf 13092162 13092162))) (.spC (.spT (.lf 15768624 15768624) (.lf 17054447 17137675)) (.spT (.lf 15754704 15754704) (.lf 17046127 17129356)))) (.spT (.spC (.spT (.lf 10413282 10413282) (.lf 13077070 13077070)) (.spT (.lf 10397019 10397019) (.lf 13062051 13062051))) (.spC (.spT (.lf 15740857 15740857) (.lf 17029473 17112679)) (.spT (.lf 15727082 15727082) (.lf 17021170 17104376))))) (.spC (.spT (.lf 22416454 22416454) (.lf 27740293 27740293)) (.spT (.lf 22394985 22394985) (.lf 27723805 27723805)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10380830 10380830) (.lf 13047104 13047104)) (.spT (.lf 10364714 10364714) (.lf 13032231 13032231))) (.spC (.spT (.lf 15713379 15713379) (.lf 17007551 17093539)) (.spT (.lf 15699747 15699747) (.lf 16990950 17076938)))) (.spT (.spC (.spT (.lf 10348672 10348672) (.lf 13017428 13017428)) (.spT (.lf 10332701 10332701) (.lf 13002698 13002698))) (.spC (.spT (.lf 15686185 15686185) (.lf 16974478 17060439)) (.spT (.lf 15672694 15672694) (.lf 16966194 17052155))))) (.spC (.spT (.lf 22373793 22373793) (.lf 27707584 27707584)) (.spT (.lf 22352872 22352872) (.lf 27691626 27691626)))) (.spT (.spC (.spT (.spC (.spT (.lf 10316803 10316803) (.lf 12988038 12988038)) (.spT (.lf 10300976 10300976) (.lf 12973448 12973448))) (.spC (.spT (.lf 15659272 15659272) (.lf 16955300 17041302)) (.spT (.lf 15645920 15645920) (.lf 16938750 17024752)))) (.spT (.spC (.spT (.lf 10285220 10285220) (.lf 12958928 12958928)) (.spT (.lf 10269535 10269535) (.lf 12944478 12944478))) (.spC (.spT (.lf 15632636 15632636) (.lf 16930540 17016514)) (.spT (.lf 15619421 15619421) (.lf 16914022 16999997))))) (.spC (.spT (.lf 22332221 22332221) (.lf 27675927 27675927)) (.spT (.lf 22311834 22311834) (.lf 27660485 27660485))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10253920 10253920) (.lf 12930097 12930097)) (.spT (.lf 10238374 10238374) (.lf 12915784 12915784))) (.spC (.spT (.lf 15606273 15606273) (.lf 16903211 16992678)) (.spT (.lf 15593193 15593193) (.lf 16886720 16976187)))) (.spT (.spC (.spT (.spC (.lf 10205373 10260149) (.lf 10219039 10219039)) (.lf 12901539 12901539)) (.spT (.spC (.lf 10211335 10211335) (.lf 10203648 10203648)) (.lf 12887362 12887362))) (.spC (.spT (.lf 15580180 15580180) (.lf 16878475 16966618)) (.spT (.lf 15567234 15567234) (.lf 16862008 16950151))))) (.spC (.spT (.lf 22291708 22291708) (.lf 27645295 27645295)) (.spT (.lf 22271841 22271841) (.lf 27630354 27630354)))) (.spT (.spC (.spT (.spC (.spT (.spC (.lf 10171884 10223777) (.spT (.lf 9517973 9517973) (.lf 10166917 10213843))) (.lf 12873252 12873252)) (.spT (.spC (.lf 10145789 10197682) (.spT (.lf 9502411 9502411) (.lf 10150743 10197682))) (.lf 12859208 12859208))) (.spC (.spT (.lf 15554353 15554353) (.lf 16845533 16941932)) (.spT (.lf 15541538 15541538) (.lf 16837316 16925497)))) (.spT (.spC (.spT (.spC (.lf 10130915 10182841) (.spT (.lf 9486917 9486917) (.lf 10135862 10182841))) (.lf 12845231 12845231)) (.spT (.spC (.spT (.lf 9479195 9479195) (.lf 10125973 10172301)) (.spT (.lf 9471489 9471489) (.lf 10121032 10167359))) (.lf 12831320 12831320))) (.spC (.spT (.lf 15528788 15528788) (.lf 16823854 16911984)) (.spT (.lf 15516103 15516103) (.lf 16815640 16903770))))) (.spC (.spT (.lf 22252227 22252227) (.lf 27615659 27615659)) (.spT (.lf 22232865 22232865) (.lf 27601206 27601206)))))) = true) :=
  ⟨c4_B0a_sub_73, c4_B0a_sub_74⟩
