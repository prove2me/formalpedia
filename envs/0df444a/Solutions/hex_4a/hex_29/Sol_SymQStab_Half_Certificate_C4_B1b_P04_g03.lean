-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P04_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:41:00.327134+00:00
-- url     : https://prove2.me/submissions/655c93a4-71c6-44da-ab79-1eec2ebe6641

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

private theorem c4_B1b_sub_84_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10430131 10430131) (.lf 11202367 12123214)) (.spT (.lf 10415844 10415844) (.lf 11191438 12106820))) (.lf 16805047 16805047)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_84_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10401618 10401618) (.lf 11180572 12088541)) (.spT (.lf 10387452 10387452) (.lf 11164211 12077634))) (.lf 16774715 16774715)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_84_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21910700 21910700) (.lf 23394053 25358033)) (.spT (.lf 21878865 21878865) (.lf 23371252 25323831))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_84_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10373347 10373347) (.lf 11153303 12062895)) (.spT (.lf 10359301 10359301) (.lf 11142416 12046565))) (.lf 16744677 16744677)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_84_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10345315 10345315) (.lf 11126150 12029518)) (.spT (.lf 10331387 10331387) (.lf 11115284 12018653))) (.lf 16714930 16714930)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_84_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21847366 21847366) (.lf 23340853 25288502)) (.spT (.lf 21816198 21816198) (.lf 23306645 25242892))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_84_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10317518 10317518) (.lf 11098952 12003371)) (.spT (.lf 10303708 10303708) (.lf 11088108 11987105))) (.lf 16685468 16685468)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_84_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10289955 10289955) (.lf 11077317 11971282)) (.spT (.lf 10276260 10276260) (.lf 11061082 11955048))) (.lf 16656290 16656290)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_84_p8 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21785358 21785358) (.lf 23283835 25215879)) (.spT (.lf 21754842 21754842) (.lf 23261097 25181771))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_84_p9 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10262622 10262622) (.lf 11050296 11942307)) (.spT (.lf 10249041 10249041) (.lf 11034093 11926104))) (.lf 16627391 16627391)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_84_p10 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10235516 10235516) (.lf 11023344 11910344)) (.spT (.lf 10222048 10222048) (.lf 11007173 11894173))) (.lf 16598769 16598769)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_84_p11 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21724645 21724645) (.lf 23227056 25148902)) (.spT (.lf 21694764 21694764) (.lf 23204384 25114894))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_84 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10430131 10430131) (.lf 11202367 12123214)) (.spT (.lf 10415844 10415844) (.lf 11191438 12106820))) (.lf 16805047 16805047)) (.spT (.spC (.spT (.lf 10401618 10401618) (.lf 11180572 12088541)) (.spT (.lf 10387452 10387452) (.lf 11164211 12077634))) (.lf 16774715 16774715))) (.spC (.spT (.lf 21910700 21910700) (.lf 23394053 25358033)) (.spT (.lf 21878865 21878865) (.lf 23371252 25323831)))) (.spT (.spC (.spT (.spC (.spT (.lf 10373347 10373347) (.lf 11153303 12062895)) (.spT (.lf 10359301 10359301) (.lf 11142416 12046565))) (.lf 16744677 16744677)) (.spT (.spC (.spT (.lf 10345315 10345315) (.lf 11126150 12029518)) (.spT (.lf 10331387 10331387) (.lf 11115284 12018653))) (.lf 16714930 16714930))) (.spC (.spT (.lf 21847366 21847366) (.lf 23340853 25288502)) (.spT (.lf 21816198 21816198) (.lf 23306645 25242892))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10317518 10317518) (.lf 11098952 12003371)) (.spT (.lf 10303708 10303708) (.lf 11088108 11987105))) (.lf 16685468 16685468)) (.spT (.spC (.spT (.lf 10289955 10289955) (.lf 11077317 11971282)) (.spT (.lf 10276260 10276260) (.lf 11061082 11955048))) (.lf 16656290 16656290))) (.spC (.spT (.lf 21785358 21785358) (.lf 23283835 25215879)) (.spT (.lf 21754842 21754842) (.lf 23261097 25181771)))) (.spT (.spC (.spT (.spC (.spT (.lf 10262622 10262622) (.lf 11050296 11942307)) (.spT (.lf 10249041 10249041) (.lf 11034093 11926104))) (.lf 16627391 16627391)) (.spT (.spC (.spT (.lf 10235516 10235516) (.lf 11023344 11910344)) (.spT (.lf 10222048 10222048) (.lf 11007173 11894173))) (.lf 16598769 16598769))) (.spC (.spT (.lf 21724645 21724645) (.lf 23227056 25148902)) (.spT (.lf 21694764 21694764) (.lf 23204384 25114894)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩) (by decide +kernel) c4_B1b_sub_84_p0 c4_B1b_sub_84_p1) c4_B1b_sub_84_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩) (by decide +kernel) c4_B1b_sub_84_p3 c4_B1b_sub_84_p4) c4_B1b_sub_84_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩) (by decide +kernel) c4_B1b_sub_84_p6 c4_B1b_sub_84_p7) c4_B1b_sub_84_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩) (by decide +kernel) c4_B1b_sub_84_p9 c4_B1b_sub_84_p10) c4_B1b_sub_84_p11)))

private theorem c4_B1b_sub_85_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10208635 10208635) (.lf 11001926 11885992)) (.spT (.lf 10195278 10195278) (.lf 10985786 11869852))) (.lf 16570419 16570419)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_85_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10181976 10181976) (.lf 10975069 11854154)) (.spT (.lf 10168729 10168729) (.lf 10964330 11838045))) (.lf 16542339 16542339)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_85_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21665195 21665195) (.lf 23170591 25073561)) (.spT (.lf 21635935 21635935) (.lf 23147985 25039653))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_85_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10155536 10155536) (.lf 10953685 11825431)) (.spT (.lf 10142398 10142398) (.lf 10932249 11809354))) (.lf 16514526 16514526)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_85_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10129313 10129313) (.lf 10922796 11800238)) (.spT (.lf 10116282 10116282) (.lf 10912150 11778946))) (.lf 16486976 16486976)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_85_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21606979 21606979) (.lf 23125380 25018216)) (.spT (.lf 21578325 21578325) (.lf 23091571 24973138))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_85_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10103304 10103304) (.lf 10901483 11773949)) (.spT (.lf 10090379 10090379) (.lf 10890858 11752698))) (.lf 16459687 16459687)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_85_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10077507 10077507) (.lf 10880149 11746482)) (.spT (.lf 10064687 10064687) (.lf 10858941 11725273))) (.lf 16432654 16432654)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_85_p8 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21549968 21549968) (.lf 23057674 24938038)) (.spT (.lf 21521905 21521905) (.lf 23046437 24915564))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_85_p9 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10051919 10051919) (.lf 10848378 11710983)) (.spT (.lf 10039203 10039203) (.lf 10843081 11700389))) (.lf 16405876 16405876)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_85_p10 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10026538 10026538) (.lf 10827065 11690249)) (.spT (.lf 10013925 10013925) (.lf 10816502 11674405))) (.lf 16379349 16379349)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_85_p11 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21494133 21494133) (.lf 23012683 24885735)) (.spT (.lf 21466648 21466648) (.lf 22990254 24852091))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_85 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10208635 10208635) (.lf 11001926 11885992)) (.spT (.lf 10195278 10195278) (.lf 10985786 11869852))) (.lf 16570419 16570419)) (.spT (.spC (.spT (.lf 10181976 10181976) (.lf 10975069 11854154)) (.spT (.lf 10168729 10168729) (.lf 10964330 11838045))) (.lf 16542339 16542339))) (.spC (.spT (.lf 21665195 21665195) (.lf 23170591 25073561)) (.spT (.lf 21635935 21635935) (.lf 23147985 25039653)))) (.spT (.spC (.spT (.spC (.spT (.lf 10155536 10155536) (.lf 10953685 11825431)) (.spT (.lf 10142398 10142398) (.lf 10932249 11809354))) (.lf 16514526 16514526)) (.spT (.spC (.spT (.lf 10129313 10129313) (.lf 10922796 11800238)) (.spT (.lf 10116282 10116282) (.lf 10912150 11778946))) (.lf 16486976 16486976))) (.spC (.spT (.lf 21606979 21606979) (.lf 23125380 25018216)) (.spT (.lf 21578325 21578325) (.lf 23091571 24973138))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10103304 10103304) (.lf 10901483 11773949)) (.spT (.lf 10090379 10090379) (.lf 10890858 11752698))) (.lf 16459687 16459687)) (.spT (.spC (.spT (.lf 10077507 10077507) (.lf 10880149 11746482)) (.spT (.lf 10064687 10064687) (.lf 10858941 11725273))) (.lf 16432654 16432654))) (.spC (.spT (.lf 21549968 21549968) (.lf 23057674 24938038)) (.spT (.lf 21521905 21521905) (.lf 23046437 24915564)))) (.spT (.spC (.spT (.spC (.spT (.lf 10051919 10051919) (.lf 10848378 11710983)) (.spT (.lf 10039203 10039203) (.lf 10843081 11700389))) (.lf 16405876 16405876)) (.spT (.spC (.spT (.lf 10026538 10026538) (.lf 10827065 11690249)) (.spT (.lf 10013925 10013925) (.lf 10816502 11674405))) (.lf 16379349 16379349))) (.spC (.spT (.lf 21494133 21494133) (.lf 23012683 24885735)) (.spT (.lf 21466648 21466648) (.lf 22990254 24852091)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩) (by decide +kernel) c4_B1b_sub_85_p0 c4_B1b_sub_85_p1) c4_B1b_sub_85_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩) (by decide +kernel) c4_B1b_sub_85_p3 c4_B1b_sub_85_p4) c4_B1b_sub_85_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩) (by decide +kernel) c4_B1b_sub_85_p6 c4_B1b_sub_85_p7) c4_B1b_sub_85_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩) (by decide +kernel) c4_B1b_sub_85_p9 c4_B1b_sub_85_p10) c4_B1b_sub_85_p11)))

private theorem c4_B1b_sub_86_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10001362 10001362) (.lf 10806227 11659698)) (.spT (.lf 9988849 9988849) (.lf 10795674 11649145))) (.lf 16353071 16353071)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_86_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9976387 9976387) (.lf 10785038 11632406)) (.spT (.lf 9963975 9963975) (.lf 10769240 11616607))) (.lf 16327038 16327038)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_86_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21439448 21439448) (.lf 22952369 24811498)) (.spT (.lf 21412528 21412528) (.lf 22952369 24788995))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_86_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9951612 9951612) (.lf 10758810 11607723)) (.spT (.lf 9939299 9939299) (.lf 10748299 11591955))) (.lf 16301247 16301247)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_86_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9927035 9927035) (.lf 10737751 11579167)) (.spT (.lf 9914819 9914819) (.lf 10721999 11568665))) (.lf 16275697 16275697)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_86_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21385886 21385886) (.lf 22923247 24765188)) (.spT (.lf 21359518 21359518) (.lf 22900948 24742889))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_86_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9902652 9902652) (.lf 10717262 11549737)) (.spT (.lf 9890534 9890534) (.lf 10706776 11539250))) (.lf 16250384 16250384)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_86_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9878463 9878463) (.lf 10691745 11529330)) (.spT (.lf 9866440 9866440) (.lf 10681303 11518889))) (.lf 16225305 16225305)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_86_p8 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21333421 21333421) (.lf 22874148 24697371)) (.spT (.lf 21307593 21307593) (.lf 22851766 24674989))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_86_p9 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9854465 9854465) (.lf 10670376 11499449)) (.spT (.lf 9842536 9842536) (.lf 10659935 11483788))) (.lf 16200459 16200459)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_86_p10 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9830655 9830655) (.lf 10644930 11474378)) (.spT (.lf 9818820 9818820) (.lf 10634534 11463983))) (.lf 15520665 16727827)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_86_p11 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21282030 21282030) (.lf 22818384 24640634)) (.spT (.lf 21256729 21256729) (.lf 22796057 24618307))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_86 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10001362 10001362) (.lf 10806227 11659698)) (.spT (.lf 9988849 9988849) (.lf 10795674 11649145))) (.lf 16353071 16353071)) (.spT (.spC (.spT (.lf 9976387 9976387) (.lf 10785038 11632406)) (.spT (.lf 9963975 9963975) (.lf 10769240 11616607))) (.lf 16327038 16327038))) (.spC (.spT (.lf 21439448 21439448) (.lf 22952369 24811498)) (.spT (.lf 21412528 21412528) (.lf 22952369 24788995)))) (.spT (.spC (.spT (.spC (.spT (.lf 9951612 9951612) (.lf 10758810 11607723)) (.spT (.lf 9939299 9939299) (.lf 10748299 11591955))) (.lf 16301247 16301247)) (.spT (.spC (.spT (.lf 9927035 9927035) (.lf 10737751 11579167)) (.spT (.lf 9914819 9914819) (.lf 10721999 11568665))) (.lf 16275697 16275697))) (.spC (.spT (.lf 21385886 21385886) (.lf 22923247 24765188)) (.spT (.lf 21359518 21359518) (.lf 22900948 24742889))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9902652 9902652) (.lf 10717262 11549737)) (.spT (.lf 9890534 9890534) (.lf 10706776 11539250))) (.lf 16250384 16250384)) (.spT (.spC (.spT (.lf 9878463 9878463) (.lf 10691745 11529330)) (.spT (.lf 9866440 9866440) (.lf 10681303 11518889))) (.lf 16225305 16225305))) (.spC (.spT (.lf 21333421 21333421) (.lf 22874148 24697371)) (.spT (.lf 21307593 21307593) (.lf 22851766 24674989)))) (.spT (.spC (.spT (.spC (.spT (.lf 9854465 9854465) (.lf 10670376 11499449)) (.spT (.lf 9842536 9842536) (.lf 10659935 11483788))) (.lf 16200459 16200459)) (.spT (.spC (.spT (.lf 9830655 9830655) (.lf 10644930 11474378)) (.spT (.lf 9818820 9818820) (.lf 10634534 11463983))) (.lf 15520665 16727827))) (.spC (.spT (.lf 21282030 21282030) (.lf 22818384 24640634)) (.spT (.lf 21256729 21256729) (.lf 22796057 24618307)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩) (by decide +kernel) c4_B1b_sub_86_p0 c4_B1b_sub_86_p1) c4_B1b_sub_86_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩) (by decide +kernel) c4_B1b_sub_86_p3 c4_B1b_sub_86_p4) c4_B1b_sub_86_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩) (by decide +kernel) c4_B1b_sub_86_p6 c4_B1b_sub_86_p7) c4_B1b_sub_86_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩) (by decide +kernel) c4_B1b_sub_86_p9 c4_B1b_sub_86_p10) c4_B1b_sub_86_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10430131 10430131) (.lf 11202367 12123214)) (.spT (.lf 10415844 10415844) (.lf 11191438 12106820))) (.lf 16805047 16805047)) (.spT (.spC (.spT (.lf 10401618 10401618) (.lf 11180572 12088541)) (.spT (.lf 10387452 10387452) (.lf 11164211 12077634))) (.lf 16774715 16774715))) (.spC (.spT (.lf 21910700 21910700) (.lf 23394053 25358033)) (.spT (.lf 21878865 21878865) (.lf 23371252 25323831)))) (.spT (.spC (.spT (.spC (.spT (.lf 10373347 10373347) (.lf 11153303 12062895)) (.spT (.lf 10359301 10359301) (.lf 11142416 12046565))) (.lf 16744677 16744677)) (.spT (.spC (.spT (.lf 10345315 10345315) (.lf 11126150 12029518)) (.spT (.lf 10331387 10331387) (.lf 11115284 12018653))) (.lf 16714930 16714930))) (.spC (.spT (.lf 21847366 21847366) (.lf 23340853 25288502)) (.spT (.lf 21816198 21816198) (.lf 23306645 25242892))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10317518 10317518) (.lf 11098952 12003371)) (.spT (.lf 10303708 10303708) (.lf 11088108 11987105))) (.lf 16685468 16685468)) (.spT (.spC (.spT (.lf 10289955 10289955) (.lf 11077317 11971282)) (.spT (.lf 10276260 10276260) (.lf 11061082 11955048))) (.lf 16656290 16656290))) (.spC (.spT (.lf 21785358 21785358) (.lf 23283835 25215879)) (.spT (.lf 21754842 21754842) (.lf 23261097 25181771)))) (.spT (.spC (.spT (.spC (.spT (.lf 10262622 10262622) (.lf 11050296 11942307)) (.spT (.lf 10249041 10249041) (.lf 11034093 11926104))) (.lf 16627391 16627391)) (.spT (.spC (.spT (.lf 10235516 10235516) (.lf 11023344 11910344)) (.spT (.lf 10222048 10222048) (.lf 11007173 11894173))) (.lf 16598769 16598769))) (.spC (.spT (.lf 21724645 21724645) (.lf 23227056 25148902)) (.spT (.lf 21694764 21694764) (.lf 23204384 25114894)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10208635 10208635) (.lf 11001926 11885992)) (.spT (.lf 10195278 10195278) (.lf 10985786 11869852))) (.lf 16570419 16570419)) (.spT (.spC (.spT (.lf 10181976 10181976) (.lf 10975069 11854154)) (.spT (.lf 10168729 10168729) (.lf 10964330 11838045))) (.lf 16542339 16542339))) (.spC (.spT (.lf 21665195 21665195) (.lf 23170591 25073561)) (.spT (.lf 21635935 21635935) (.lf 23147985 25039653)))) (.spT (.spC (.spT (.spC (.spT (.lf 10155536 10155536) (.lf 10953685 11825431)) (.spT (.lf 10142398 10142398) (.lf 10932249 11809354))) (.lf 16514526 16514526)) (.spT (.spC (.spT (.lf 10129313 10129313) (.lf 10922796 11800238)) (.spT (.lf 10116282 10116282) (.lf 10912150 11778946))) (.lf 16486976 16486976))) (.spC (.spT (.lf 21606979 21606979) (.lf 23125380 25018216)) (.spT (.lf 21578325 21578325) (.lf 23091571 24973138))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10103304 10103304) (.lf 10901483 11773949)) (.spT (.lf 10090379 10090379) (.lf 10890858 11752698))) (.lf 16459687 16459687)) (.spT (.spC (.spT (.lf 10077507 10077507) (.lf 10880149 11746482)) (.spT (.lf 10064687 10064687) (.lf 10858941 11725273))) (.lf 16432654 16432654))) (.spC (.spT (.lf 21549968 21549968) (.lf 23057674 24938038)) (.spT (.lf 21521905 21521905) (.lf 23046437 24915564)))) (.spT (.spC (.spT (.spC (.spT (.lf 10051919 10051919) (.lf 10848378 11710983)) (.spT (.lf 10039203 10039203) (.lf 10843081 11700389))) (.lf 16405876 16405876)) (.spT (.spC (.spT (.lf 10026538 10026538) (.lf 10827065 11690249)) (.spT (.lf 10013925 10013925) (.lf 10816502 11674405))) (.lf 16379349 16379349))) (.spC (.spT (.lf 21494133 21494133) (.lf 23012683 24885735)) (.spT (.lf 21466648 21466648) (.lf 22990254 24852091)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10001362 10001362) (.lf 10806227 11659698)) (.spT (.lf 9988849 9988849) (.lf 10795674 11649145))) (.lf 16353071 16353071)) (.spT (.spC (.spT (.lf 9976387 9976387) (.lf 10785038 11632406)) (.spT (.lf 9963975 9963975) (.lf 10769240 11616607))) (.lf 16327038 16327038))) (.spC (.spT (.lf 21439448 21439448) (.lf 22952369 24811498)) (.spT (.lf 21412528 21412528) (.lf 22952369 24788995)))) (.spT (.spC (.spT (.spC (.spT (.lf 9951612 9951612) (.lf 10758810 11607723)) (.spT (.lf 9939299 9939299) (.lf 10748299 11591955))) (.lf 16301247 16301247)) (.spT (.spC (.spT (.lf 9927035 9927035) (.lf 10737751 11579167)) (.spT (.lf 9914819 9914819) (.lf 10721999 11568665))) (.lf 16275697 16275697))) (.spC (.spT (.lf 21385886 21385886) (.lf 22923247 24765188)) (.spT (.lf 21359518 21359518) (.lf 22900948 24742889))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9902652 9902652) (.lf 10717262 11549737)) (.spT (.lf 9890534 9890534) (.lf 10706776 11539250))) (.lf 16250384 16250384)) (.spT (.spC (.spT (.lf 9878463 9878463) (.lf 10691745 11529330)) (.spT (.lf 9866440 9866440) (.lf 10681303 11518889))) (.lf 16225305 16225305))) (.spC (.spT (.lf 21333421 21333421) (.lf 22874148 24697371)) (.spT (.lf 21307593 21307593) (.lf 22851766 24674989)))) (.spT (.spC (.spT (.spC (.spT (.lf 9854465 9854465) (.lf 10670376 11499449)) (.spT (.lf 9842536 9842536) (.lf 10659935 11483788))) (.lf 16200459 16200459)) (.spT (.spC (.spT (.lf 9830655 9830655) (.lf 10644930 11474378)) (.spT (.lf 9818820 9818820) (.lf 10634534 11463983))) (.lf 15520665 16727827))) (.spC (.spT (.lf 21282030 21282030) (.lf 22818384 24640634)) (.spT (.lf 21256729 21256729) (.lf 22796057 24618307)))))) = true) :=
  ⟨c4_B1b_sub_84, c4_B1b_sub_85, c4_B1b_sub_86⟩
