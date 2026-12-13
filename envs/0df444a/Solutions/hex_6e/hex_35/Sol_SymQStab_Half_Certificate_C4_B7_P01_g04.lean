-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P01_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:18:16.185039+00:00
-- url     : https://prove2.me/submissions/2dd594ef-4177-4251-a7dc-178900d10ee0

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
import Definitions.hex_ce.hex_48.Def_YuHalf_Cert_Data_C4_B7_Base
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

private theorem c4_B7_sub_49_p0 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12541825 18794397) (.lf 14728014 22131213)) (.spT (.lf 12480585 18710011) (.lf 14656100 22030533))) (.lf 19236590 28922842)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_49_p1 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12330103 18521273) (.lf 14613455 21946301)) (.spT (.lf 12281844 18448885) (.lf 14556260 21860508))) (.lf 19124314 28698291)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_49_p2 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12255073 18363315) (.lf 14524531 21767502)) (.spT (.lf 12219275 18288403) (.lf 14482103 21682646))) (.lf 19012402 28511674)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_49_p3 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12177539 18213882) (.lf 14432638 21596532)) (.spT (.lf 12135977 18126911) (.lf 14383380 21498015))) (.lf 18919749 28307837)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_49_p4 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12109256 18078159) (.lf 14351711 21441841)) (.spT (.lf 12073986 17990420) (.lf 14309910 21344305))) (.lf 18828020 28124558)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_49_p5 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12038625 17926444) (.lf 14268000 21270506)) (.spT (.lf 11975707 17818201) (.lf 14226362 21180290))) (.lf 18754616 27941049)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_49_p6 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11912996 17719589) (.lf 14184777 21099556)) (.spT (.lf 11878231 17646662) (.lf 14143382 21016765))) (.lf 18645223 27758787)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_49_p7 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11843465 17583551) (.lf 14101986 20943790)) (.spT (.lf 11808835 17510909) (.lf 14060753 20861322))) (.lf 18572532 27577060)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_49_p8 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11773550 17442112) (.lf 14018739 20782515)) (.spT (.lf 11695923 17325592) (.lf 13991385 20714131))) (.lf 18480906 27410413)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_49_p9 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11710442 17316799) (.lf 13943596 20639296)) (.spT (.lf 11627504 17195651) (.lf 13909537 20564368))) (.lf 18408786 27248142)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_49_p10 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11601579 17185944) (.lf 13878524 20492936)) (.spT (.lf 11567722 17121342) (.lf 13838023 20418683))) (.lf 18337190 27086991)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_49_p11 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11533865 17058798) (.lf 13797521 20346489)) (.spT (.lf 11505789 16945862) (.lf 13763934 20279315))) (.lf 18247915 26908440)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_49_p12 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11477709 16882325) (.lf 13730344 20207642)) (.spT (.lf 11444149 16825136) (.lf 13690196 20140730))) (.lf 18176768 26757392)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_49_p13 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11421818 16760135) (.lf 13663484 20069260)) (.spT (.lf 11388389 16703169) (.lf 13623493 20002609))) (.lf 18105903 26606804)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_49_p14 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11362508 16648178) (.lf 13592533 19940120)) (.spT (.lf 11329381 16578519) (.lf 13552905 19860863))) (.lf 18035314 26465592)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_49_p15 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11307211 16531435) (.lf 13526383 19807356)) (.spT (.lf 11285212 16472018) (.lf 13500067 19741566))) (.lf 17965001 26307388)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_49 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12541825 18794397) (.lf 14728014 22131213)) (.spT (.lf 12480585 18710011) (.lf 14656100 22030533))) (.lf 19236590 28922842)) (.spT (.spC (.spT (.lf 12330103 18521273) (.lf 14613455 21946301)) (.spT (.lf 12281844 18448885) (.lf 14556260 21860508))) (.lf 19124314 28698291))) (.spC (.spT (.spC (.spT (.lf 12255073 18363315) (.lf 14524531 21767502)) (.spT (.lf 12219275 18288403) (.lf 14482103 21682646))) (.lf 19012402 28511674)) (.spT (.spC (.spT (.lf 12177539 18213882) (.lf 14432638 21596532)) (.spT (.lf 12135977 18126911) (.lf 14383380 21498015))) (.lf 18919749 28307837)))) (.spC (.spC (.spT (.spC (.spT (.lf 12109256 18078159) (.lf 14351711 21441841)) (.spT (.lf 12073986 17990420) (.lf 14309910 21344305))) (.lf 18828020 28124558)) (.spT (.spC (.spT (.lf 12038625 17926444) (.lf 14268000 21270506)) (.spT (.lf 11975707 17818201) (.lf 14226362 21180290))) (.lf 18754616 27941049))) (.spC (.spT (.spC (.spT (.lf 11912996 17719589) (.lf 14184777 21099556)) (.spT (.lf 11878231 17646662) (.lf 14143382 21016765))) (.lf 18645223 27758787)) (.spT (.spC (.spT (.lf 11843465 17583551) (.lf 14101986 20943790)) (.spT (.lf 11808835 17510909) (.lf 14060753 20861322))) (.lf 18572532 27577060))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11773550 17442112) (.lf 14018739 20782515)) (.spT (.lf 11695923 17325592) (.lf 13991385 20714131))) (.lf 18480906 27410413)) (.spT (.spC (.spT (.lf 11710442 17316799) (.lf 13943596 20639296)) (.spT (.lf 11627504 17195651) (.lf 13909537 20564368))) (.lf 18408786 27248142))) (.spC (.spT (.spC (.spT (.lf 11601579 17185944) (.lf 13878524 20492936)) (.spT (.lf 11567722 17121342) (.lf 13838023 20418683))) (.lf 18337190 27086991)) (.spT (.spC (.spT (.lf 11533865 17058798) (.lf 13797521 20346489)) (.spT (.lf 11505789 16945862) (.lf 13763934 20279315))) (.lf 18247915 26908440)))) (.spC (.spC (.spT (.spC (.spT (.lf 11477709 16882325) (.lf 13730344 20207642)) (.spT (.lf 11444149 16825136) (.lf 13690196 20140730))) (.lf 18176768 26757392)) (.spT (.spC (.spT (.lf 11421818 16760135) (.lf 13663484 20069260)) (.spT (.lf 11388389 16703169) (.lf 13623493 20002609))) (.lf 18105903 26606804))) (.spC (.spT (.spC (.spT (.lf 11362508 16648178) (.lf 13592533 19940120)) (.spT (.lf 11329381 16578519) (.lf 13552905 19860863))) (.lf 18035314 26465592)) (.spT (.spC (.spT (.lf 11307211 16531435) (.lf 13526383 19807356)) (.spT (.lf 11285212 16472018) (.lf 13500067 19741566))) (.lf 17965001 26307388)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) c4_B7_sub_49_p0 c4_B7_sub_49_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) c4_B7_sub_49_p2 c4_B7_sub_49_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) c4_B7_sub_49_p4 c4_B7_sub_49_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) c4_B7_sub_49_p6 c4_B7_sub_49_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) c4_B7_sub_49_p8 c4_B7_sub_49_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) c4_B7_sub_49_p10 c4_B7_sub_49_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) c4_B7_sub_49_p12 c4_B7_sub_49_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) c4_B7_sub_49_p14 c4_B7_sub_49_p15))))

private theorem c4_B7_sub_50_p0 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11254070 16423802) (.lf 13462813 19684327)) (.spT (.lf 11221195 16361228) (.lf 13423486 19612228))) (.lf 17897981 26173219)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_50_p1 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11193821 16305220) (.lf 13390739 19548289)) (.spT (.lf 11166532 16247837) (.lf 13358095 19483001))) (.lf 17828204 26024941)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_50_p2 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11144797 16197078) (.lf 13332094 19425944)) (.spT (.lf 11117615 16146422) (.lf 13299576 19367413))) (.lf 17758782 25894719)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_50_p3 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11090496 16093138) (.lf 13267135 19306272)) (.spT (.lf 11068813 16034575) (.lf 13241197 19241428))) (.lf 17706805 25756114)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_50_p4 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10995486 15940928) (.lf 13215232 19193114)) (.spT (.lf 10963241 15885874) (.lf 13176478 19128523))) (.lf 17637534 25617723)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_50_p5 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10941902 15829467) (.lf 13150831 19065805)) (.spT (.lf 10909751 15787455) (.lf 13112190 19014283))) (.lf 17585962 25497389)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_50_p6 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10848073 15734347) (.lf 13099560 18958066)) (.spT (.lf 10867218 15679668) (.lf 13061070 18893916))) (.lf 17517401 25377407)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_50_p7 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10798004 15635590) (.lf 13039100 18844431)) (.spT (.lf 10777037 15591184) (.lf 13013781 18793794))) (.lf 17466130 25257776)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_50_p8 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10755449 15537183) (.lf 12987712 18733378)) (.spT (.lf 10724092 15496015) (.lf 12949847 18682891))) (.lf 21903802 31521933)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_50_p9 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10703157 15424659) (.lf 12924567 18630557)) (.spT (.lf 10687524 15379002) (.lf 12905690 18580218))) (.lf 21839756 31392912)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_50_p10 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10665393 15336434) (.lf 12878966 18531021)) (.spT (.lf 10619417 15285977) (.lf 12853762 18474313))) (.lf 21754673 31249661)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_50_p11 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10594827 15217551) (.lf 12823999 18423551)) (.spT (.lf 10574174 15173804) (.lf 12799001 18373555))) (.lf 21690938 31112823)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_50_p12 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10553581 15131172) (.lf 12774074 18324690)) (.spT (.lf 10532988 15087553) (.lf 12749149 18274840))) (.lf 21627573 30976894)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_50_p13 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10512426 15042887) (.lf 12724260 18223952)) (.spT (.lf 10491894 14993183) (.lf 12699408 18168035))) (.lf 21564273 30857764)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_50_p14 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10446756 14950699) (.lf 12674738 18119383)) (.spT (.lf 10426333 14895018) (.lf 12649958 18082214))) (.lf 21501342 30856070)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_50_p15 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10405989 14850686) (.lf 12625275 18031664)) (.spT (.lf 10385605 14807455) (.lf 12600544 17982201))) (.lf 21459388 30743498)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_50 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11254070 16423802) (.lf 13462813 19684327)) (.spT (.lf 11221195 16361228) (.lf 13423486 19612228))) (.lf 17897981 26173219)) (.spT (.spC (.spT (.lf 11193821 16305220) (.lf 13390739 19548289)) (.spT (.lf 11166532 16247837) (.lf 13358095 19483001))) (.lf 17828204 26024941))) (.spC (.spT (.spC (.spT (.lf 11144797 16197078) (.lf 13332094 19425944)) (.spT (.lf 11117615 16146422) (.lf 13299576 19367413))) (.lf 17758782 25894719)) (.spT (.spC (.spT (.lf 11090496 16093138) (.lf 13267135 19306272)) (.spT (.lf 11068813 16034575) (.lf 13241197 19241428))) (.lf 17706805 25756114)))) (.spC (.spC (.spT (.spC (.spT (.lf 10995486 15940928) (.lf 13215232 19193114)) (.spT (.lf 10963241 15885874) (.lf 13176478 19128523))) (.lf 17637534 25617723)) (.spT (.spC (.spT (.lf 10941902 15829467) (.lf 13150831 19065805)) (.spT (.lf 10909751 15787455) (.lf 13112190 19014283))) (.lf 17585962 25497389))) (.spC (.spT (.spC (.spT (.lf 10848073 15734347) (.lf 13099560 18958066)) (.spT (.lf 10867218 15679668) (.lf 13061070 18893916))) (.lf 17517401 25377407)) (.spT (.spC (.spT (.lf 10798004 15635590) (.lf 13039100 18844431)) (.spT (.lf 10777037 15591184) (.lf 13013781 18793794))) (.lf 17466130 25257776))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10755449 15537183) (.lf 12987712 18733378)) (.spT (.lf 10724092 15496015) (.lf 12949847 18682891))) (.lf 21903802 31521933)) (.spT (.spC (.spT (.lf 10703157 15424659) (.lf 12924567 18630557)) (.spT (.lf 10687524 15379002) (.lf 12905690 18580218))) (.lf 21839756 31392912))) (.spC (.spT (.spC (.spT (.lf 10665393 15336434) (.lf 12878966 18531021)) (.spT (.lf 10619417 15285977) (.lf 12853762 18474313))) (.lf 21754673 31249661)) (.spT (.spC (.spT (.lf 10594827 15217551) (.lf 12823999 18423551)) (.spT (.lf 10574174 15173804) (.lf 12799001 18373555))) (.lf 21690938 31112823)))) (.spC (.spC (.spT (.spC (.spT (.lf 10553581 15131172) (.lf 12774074 18324690)) (.spT (.lf 10532988 15087553) (.lf 12749149 18274840))) (.lf 21627573 30976894)) (.spT (.spC (.spT (.lf 10512426 15042887) (.lf 12724260 18223952)) (.spT (.lf 10491894 14993183) (.lf 12699408 18168035))) (.lf 21564273 30857764))) (.spC (.spT (.spC (.spT (.lf 10446756 14950699) (.lf 12674738 18119383)) (.spT (.lf 10426333 14895018) (.lf 12649958 18082214))) (.lf 21501342 30856070)) (.spT (.spC (.spT (.lf 10405989 14850686) (.lf 12625275 18031664)) (.spT (.lf 10385605 14807455) (.lf 12600544 17982201))) (.lf 21459388 30743498)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) c4_B7_sub_50_p0 c4_B7_sub_50_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) c4_B7_sub_50_p2 c4_B7_sub_50_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) c4_B7_sub_50_p4 c4_B7_sub_50_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) c4_B7_sub_50_p6 c4_B7_sub_50_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) c4_B7_sub_50_p8 c4_B7_sub_50_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) c4_B7_sub_50_p10 c4_B7_sub_50_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) c4_B7_sub_50_p12 c4_B7_sub_50_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) c4_B7_sub_50_p14 c4_B7_sub_50_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12541825 18794397) (.lf 14728014 22131213)) (.spT (.lf 12480585 18710011) (.lf 14656100 22030533))) (.lf 19236590 28922842)) (.spT (.spC (.spT (.lf 12330103 18521273) (.lf 14613455 21946301)) (.spT (.lf 12281844 18448885) (.lf 14556260 21860508))) (.lf 19124314 28698291))) (.spC (.spT (.spC (.spT (.lf 12255073 18363315) (.lf 14524531 21767502)) (.spT (.lf 12219275 18288403) (.lf 14482103 21682646))) (.lf 19012402 28511674)) (.spT (.spC (.spT (.lf 12177539 18213882) (.lf 14432638 21596532)) (.spT (.lf 12135977 18126911) (.lf 14383380 21498015))) (.lf 18919749 28307837)))) (.spC (.spC (.spT (.spC (.spT (.lf 12109256 18078159) (.lf 14351711 21441841)) (.spT (.lf 12073986 17990420) (.lf 14309910 21344305))) (.lf 18828020 28124558)) (.spT (.spC (.spT (.lf 12038625 17926444) (.lf 14268000 21270506)) (.spT (.lf 11975707 17818201) (.lf 14226362 21180290))) (.lf 18754616 27941049))) (.spC (.spT (.spC (.spT (.lf 11912996 17719589) (.lf 14184777 21099556)) (.spT (.lf 11878231 17646662) (.lf 14143382 21016765))) (.lf 18645223 27758787)) (.spT (.spC (.spT (.lf 11843465 17583551) (.lf 14101986 20943790)) (.spT (.lf 11808835 17510909) (.lf 14060753 20861322))) (.lf 18572532 27577060))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11773550 17442112) (.lf 14018739 20782515)) (.spT (.lf 11695923 17325592) (.lf 13991385 20714131))) (.lf 18480906 27410413)) (.spT (.spC (.spT (.lf 11710442 17316799) (.lf 13943596 20639296)) (.spT (.lf 11627504 17195651) (.lf 13909537 20564368))) (.lf 18408786 27248142))) (.spC (.spT (.spC (.spT (.lf 11601579 17185944) (.lf 13878524 20492936)) (.spT (.lf 11567722 17121342) (.lf 13838023 20418683))) (.lf 18337190 27086991)) (.spT (.spC (.spT (.lf 11533865 17058798) (.lf 13797521 20346489)) (.spT (.lf 11505789 16945862) (.lf 13763934 20279315))) (.lf 18247915 26908440)))) (.spC (.spC (.spT (.spC (.spT (.lf 11477709 16882325) (.lf 13730344 20207642)) (.spT (.lf 11444149 16825136) (.lf 13690196 20140730))) (.lf 18176768 26757392)) (.spT (.spC (.spT (.lf 11421818 16760135) (.lf 13663484 20069260)) (.spT (.lf 11388389 16703169) (.lf 13623493 20002609))) (.lf 18105903 26606804))) (.spC (.spT (.spC (.spT (.lf 11362508 16648178) (.lf 13592533 19940120)) (.spT (.lf 11329381 16578519) (.lf 13552905 19860863))) (.lf 18035314 26465592)) (.spT (.spC (.spT (.lf 11307211 16531435) (.lf 13526383 19807356)) (.spT (.lf 11285212 16472018) (.lf 13500067 19741566))) (.lf 17965001 26307388)))))) = true) ∧
    (evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11254070 16423802) (.lf 13462813 19684327)) (.spT (.lf 11221195 16361228) (.lf 13423486 19612228))) (.lf 17897981 26173219)) (.spT (.spC (.spT (.lf 11193821 16305220) (.lf 13390739 19548289)) (.spT (.lf 11166532 16247837) (.lf 13358095 19483001))) (.lf 17828204 26024941))) (.spC (.spT (.spC (.spT (.lf 11144797 16197078) (.lf 13332094 19425944)) (.spT (.lf 11117615 16146422) (.lf 13299576 19367413))) (.lf 17758782 25894719)) (.spT (.spC (.spT (.lf 11090496 16093138) (.lf 13267135 19306272)) (.spT (.lf 11068813 16034575) (.lf 13241197 19241428))) (.lf 17706805 25756114)))) (.spC (.spC (.spT (.spC (.spT (.lf 10995486 15940928) (.lf 13215232 19193114)) (.spT (.lf 10963241 15885874) (.lf 13176478 19128523))) (.lf 17637534 25617723)) (.spT (.spC (.spT (.lf 10941902 15829467) (.lf 13150831 19065805)) (.spT (.lf 10909751 15787455) (.lf 13112190 19014283))) (.lf 17585962 25497389))) (.spC (.spT (.spC (.spT (.lf 10848073 15734347) (.lf 13099560 18958066)) (.spT (.lf 10867218 15679668) (.lf 13061070 18893916))) (.lf 17517401 25377407)) (.spT (.spC (.spT (.lf 10798004 15635590) (.lf 13039100 18844431)) (.spT (.lf 10777037 15591184) (.lf 13013781 18793794))) (.lf 17466130 25257776))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10755449 15537183) (.lf 12987712 18733378)) (.spT (.lf 10724092 15496015) (.lf 12949847 18682891))) (.lf 21903802 31521933)) (.spT (.spC (.spT (.lf 10703157 15424659) (.lf 12924567 18630557)) (.spT (.lf 10687524 15379002) (.lf 12905690 18580218))) (.lf 21839756 31392912))) (.spC (.spT (.spC (.spT (.lf 10665393 15336434) (.lf 12878966 18531021)) (.spT (.lf 10619417 15285977) (.lf 12853762 18474313))) (.lf 21754673 31249661)) (.spT (.spC (.spT (.lf 10594827 15217551) (.lf 12823999 18423551)) (.spT (.lf 10574174 15173804) (.lf 12799001 18373555))) (.lf 21690938 31112823)))) (.spC (.spC (.spT (.spC (.spT (.lf 10553581 15131172) (.lf 12774074 18324690)) (.spT (.lf 10532988 15087553) (.lf 12749149 18274840))) (.lf 21627573 30976894)) (.spT (.spC (.spT (.lf 10512426 15042887) (.lf 12724260 18223952)) (.spT (.lf 10491894 14993183) (.lf 12699408 18168035))) (.lf 21564273 30857764))) (.spC (.spT (.spC (.spT (.lf 10446756 14950699) (.lf 12674738 18119383)) (.spT (.lf 10426333 14895018) (.lf 12649958 18082214))) (.lf 21501342 30856070)) (.spT (.spC (.spT (.lf 10405989 14850686) (.lf 12625275 18031664)) (.spT (.lf 10385605 14807455) (.lf 12600544 17982201))) (.lf 21459388 30743498)))))) = true) :=
  ⟨c4_B7_sub_49, c4_B7_sub_50⟩
