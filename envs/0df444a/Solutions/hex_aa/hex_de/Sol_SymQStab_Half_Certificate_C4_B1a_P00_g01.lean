-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P00_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:59.738224+00:00
-- url     : https://prove2.me/submissions/cbe6b9b5-5342-4684-807e-8adcb8c428d0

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_5_p0 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11621313 11621313) (.lf 13114741 14283990)) (.spT (.lf 11574698 11574698) (.lf 13076431 14232911))) (.lf 21997371 21997371)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_5_p1 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11528583 11528583) (.lf 13025501 14181300)) (.spT (.lf 11482960 11482960) (.lf 12987414 14136866))) (.lf 21910404 21910404)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_5_p2 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11437820 11437820) (.lf 12949365 14086097)) (.spT (.lf 11393156 11393156) (.lf 12911464 14048196))) (.lf 21825429 21825429)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_5_p3 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11348960 11348960) (.lf 12858109 13999755)) (.spT (.lf 11305225 11305225) (.lf 12820549 13949675))) (.lf 21742384 21742384)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_5_p4 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11261944 11261944) (.lf 12782922 13910447)) (.spT (.lf 11219110 11219110) (.lf 12739316 13860611))) (.lf 21661207 21661207)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_5_p5 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11176716 11176716) (.lf 12708290 13821296)) (.spT (.lf 11134755 11134755) (.lf 12658696 13771702))) (.lf 21581840 21581840)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_5_p6 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11093220 11093220) (.lf 12624454 13730920)) (.spT (.lf 11052105 11052105) (.lf 12587612 13694078))) (.lf 21504228 21504228)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_5_p7 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11011405 11011405) (.lf 12544657 13644637)) (.spT (.lf 10971111 10971111) (.lf 12507977 13601844))) (.lf 21428316 21428316)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_5_p8 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10931219 10931219) (.lf 12472470 13562219)) (.spT (.lf 10891723 10891723) (.lf 12435965 13519630))) (.lf 21354053 21354053)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_5_p9 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10852616 10852616) (.lf 12399603 13480841)) (.spT (.lf 10813893 10813893) (.lf 12363240 13438418))) (.lf 21281388 21281388)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_5_p10 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10775548 10775548) (.lf 12323546 13396271)) (.spT (.lf 10737576 10737576) (.lf 12287512 13360237))) (.lf 21210276 21210276)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_5_p11 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10699971 10699971) (.lf 12263548 13326065)) (.spT (.lf 10662728 10662728) (.lf 12221714 13284230))) (.lf 21140669 21140669)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_5_p12 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10625841 10625841) (.lf 12187926 13247824)) (.spT (.lf 10589307 10589307) (.lf 12152393 13206368))) (.lf 21072525 21072525)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_5_p13 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10553119 10553119) (.lf 12116813 13166314)) (.spT (.lf 10517272 10517272) (.lf 12081419 13130919))) (.lf 21005800 21005800)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_5_p14 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10481763 10481763) (.lf 12057822 13100898)) (.spT (.lf 10446586 10446586) (.lf 12022565 13059765))) (.lf 20940454 20940454)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_5_p15 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10411736 10411736) (.lf 11987400 13024077)) (.spT (.lf 10377209 10377209) (.lf 11952281 12988957))) (.lf 20876447 20876447)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_5 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11621313 11621313) (.lf 13114741 14283990)) (.spT (.lf 11574698 11574698) (.lf 13076431 14232911))) (.lf 21997371 21997371)) (.spT (.spC (.spT (.lf 11528583 11528583) (.lf 13025501 14181300)) (.spT (.lf 11482960 11482960) (.lf 12987414 14136866))) (.lf 21910404 21910404))) (.spC (.spT (.spC (.spT (.lf 11437820 11437820) (.lf 12949365 14086097)) (.spT (.lf 11393156 11393156) (.lf 12911464 14048196))) (.lf 21825429 21825429)) (.spT (.spC (.spT (.lf 11348960 11348960) (.lf 12858109 13999755)) (.spT (.lf 11305225 11305225) (.lf 12820549 13949675))) (.lf 21742384 21742384)))) (.spC (.spC (.spT (.spC (.spT (.lf 11261944 11261944) (.lf 12782922 13910447)) (.spT (.lf 11219110 11219110) (.lf 12739316 13860611))) (.lf 21661207 21661207)) (.spT (.spC (.spT (.lf 11176716 11176716) (.lf 12708290 13821296)) (.spT (.lf 11134755 11134755) (.lf 12658696 13771702))) (.lf 21581840 21581840))) (.spC (.spT (.spC (.spT (.lf 11093220 11093220) (.lf 12624454 13730920)) (.spT (.lf 11052105 11052105) (.lf 12587612 13694078))) (.lf 21504228 21504228)) (.spT (.spC (.spT (.lf 11011405 11011405) (.lf 12544657 13644637)) (.spT (.lf 10971111 10971111) (.lf 12507977 13601844))) (.lf 21428316 21428316))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10931219 10931219) (.lf 12472470 13562219)) (.spT (.lf 10891723 10891723) (.lf 12435965 13519630))) (.lf 21354053 21354053)) (.spT (.spC (.spT (.lf 10852616 10852616) (.lf 12399603 13480841)) (.spT (.lf 10813893 10813893) (.lf 12363240 13438418))) (.lf 21281388 21281388))) (.spC (.spT (.spC (.spT (.lf 10775548 10775548) (.lf 12323546 13396271)) (.spT (.lf 10737576 10737576) (.lf 12287512 13360237))) (.lf 21210276 21210276)) (.spT (.spC (.spT (.lf 10699971 10699971) (.lf 12263548 13326065)) (.spT (.lf 10662728 10662728) (.lf 12221714 13284230))) (.lf 21140669 21140669)))) (.spC (.spC (.spT (.spC (.spT (.lf 10625841 10625841) (.lf 12187926 13247824)) (.spT (.lf 10589307 10589307) (.lf 12152393 13206368))) (.lf 21072525 21072525)) (.spT (.spC (.spT (.lf 10553119 10553119) (.lf 12116813 13166314)) (.spT (.lf 10517272 10517272) (.lf 12081419 13130919))) (.lf 21005800 21005800))) (.spC (.spT (.spC (.spT (.lf 10481763 10481763) (.lf 12057822 13100898)) (.spT (.lf 10446586 10446586) (.lf 12022565 13059765))) (.lf 20940454 20940454)) (.spT (.spC (.spT (.lf 10411736 10411736) (.lf 11987400 13024077)) (.spT (.lf 10377209 10377209) (.lf 11952281 12988957))) (.lf 20876447 20876447)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩) (by decide +kernel) c4_B1a_sub_5_p0 c4_B1a_sub_5_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩) (by decide +kernel) c4_B1a_sub_5_p2 c4_B1a_sub_5_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩) (by decide +kernel) c4_B1a_sub_5_p4 c4_B1a_sub_5_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩) (by decide +kernel) c4_B1a_sub_5_p6 c4_B1a_sub_5_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩) (by decide +kernel) c4_B1a_sub_5_p8 c4_B1a_sub_5_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩) (by decide +kernel) c4_B1a_sub_5_p10 c4_B1a_sub_5_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩) (by decide +kernel) c4_B1a_sub_5_p12 c4_B1a_sub_5_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩) (by decide +kernel) c4_B1a_sub_5_p14 c4_B1a_sub_5_p15))))

private theorem c4_B1a_sub_6_p0 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10343001 10343001) (.lf 11923691 12954005)) (.spT (.lf 10309107 10309107) (.lf 11894538 12919022))) (.lf 20813744 20813744)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_6_p1 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10275523 10275523) (.lf 11867344 12879692)) (.spT (.lf 10242244 10242244) (.lf 11832678 12850804))) (.lf 20752305 20752305)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_6_p2 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10209267 10209267) (.lf 11803840 12815515)) (.spT (.lf 10176587 10176587) (.lf 11769292 12780968))) (.lf 20692098 20692098)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_6_p3 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10144201 10144201) (.lf 11740614 12746009)) (.spT (.lf 10112104 10112104) (.lf 11711937 12711596))) (.lf 20633089 20633089)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_6_p4 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10080292 10080292) (.lf 11678990 12680154)) (.spT (.lf 10048763 10048763) (.lf 11650560 12646038))) (.lf 20575244 20575244)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_6_p5 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10017511 10017511) (.lf 11622130 12616827)) (.spT (.lf 9986534 9986534) (.lf 11593811 12582845))) (.lf 20518532 20518532)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_6_p6 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9955828 9955828) (.lf 11565560 12553891)) (.spT (.lf 9925389 9925389) (.lf 11537338 12520024))) (.lf 20462924 20462924)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_6_p7 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9895213 9895213) (.lf 11509231 12489076)) (.spT (.lf 9865299 9865299) (.lf 11481091 12460936))) (.lf 20408389 20408389)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_6_p8 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9835641 9835641) (.lf 11454593 12430398)) (.spT (.lf 9806237 9806237) (.lf 11426710 12396938))) (.lf 20354901 20354901)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_6_p9 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9777083 9777083) (.lf 11393268 12368326)) (.spT (.lf 9748177 9748177) (.lf 11371038 12340538))) (.lf 20302432 20302432)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_6_p10 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9719515 9719515) (.lf 11343892 12306952)) (.spT (.lf 9691094 9691094) (.lf 11321843 12284903))) (.lf 20250954 20250954)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_6_p11 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9662911 9662911) (.lf 11294208 12251005)) (.spT (.lf 9237742 10018583) (.lf 11261248 12218046))) (.lf 20200444 20200444)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_6_p12 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9224200 9995570) (.lf 11244739 12191808)) (.spT (.lf 9197255 9974613) (.lf 11211892 12164436))) (.lf 20150877 20150877)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_6_p13 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9157449 9928768) (.lf 11190010 12136172)) (.spT (.lf 9139581 9905782) (.lf 11168176 12108880))) (.lf 20102229 20102229)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_6_p14 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9095554 9861434) (.lf 11140965 12080923)) (.spT (.lf 9077789 9838569) (.lf 11119205 12053723))) (.lf 20054476 20054476)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_6_p15 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 9055661 9815964) (.lf 9055661 9815964)) (.lf 11092101 12025719)) (.spT (.spC (.lf 9033520 9794247) (.spT (.lf 8355272 8355272) (.lf 9033520 9789836))) (.lf 11064981 11998598))) (.lf 20007598 20007598)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_6 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10343001 10343001) (.lf 11923691 12954005)) (.spT (.lf 10309107 10309107) (.lf 11894538 12919022))) (.lf 20813744 20813744)) (.spT (.spC (.spT (.lf 10275523 10275523) (.lf 11867344 12879692)) (.spT (.lf 10242244 10242244) (.lf 11832678 12850804))) (.lf 20752305 20752305))) (.spC (.spT (.spC (.spT (.lf 10209267 10209267) (.lf 11803840 12815515)) (.spT (.lf 10176587 10176587) (.lf 11769292 12780968))) (.lf 20692098 20692098)) (.spT (.spC (.spT (.lf 10144201 10144201) (.lf 11740614 12746009)) (.spT (.lf 10112104 10112104) (.lf 11711937 12711596))) (.lf 20633089 20633089)))) (.spC (.spC (.spT (.spC (.spT (.lf 10080292 10080292) (.lf 11678990 12680154)) (.spT (.lf 10048763 10048763) (.lf 11650560 12646038))) (.lf 20575244 20575244)) (.spT (.spC (.spT (.lf 10017511 10017511) (.lf 11622130 12616827)) (.spT (.lf 9986534 9986534) (.lf 11593811 12582845))) (.lf 20518532 20518532))) (.spC (.spT (.spC (.spT (.lf 9955828 9955828) (.lf 11565560 12553891)) (.spT (.lf 9925389 9925389) (.lf 11537338 12520024))) (.lf 20462924 20462924)) (.spT (.spC (.spT (.lf 9895213 9895213) (.lf 11509231 12489076)) (.spT (.lf 9865299 9865299) (.lf 11481091 12460936))) (.lf 20408389 20408389))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9835641 9835641) (.lf 11454593 12430398)) (.spT (.lf 9806237 9806237) (.lf 11426710 12396938))) (.lf 20354901 20354901)) (.spT (.spC (.spT (.lf 9777083 9777083) (.lf 11393268 12368326)) (.spT (.lf 9748177 9748177) (.lf 11371038 12340538))) (.lf 20302432 20302432))) (.spC (.spT (.spC (.spT (.lf 9719515 9719515) (.lf 11343892 12306952)) (.spT (.lf 9691094 9691094) (.lf 11321843 12284903))) (.lf 20250954 20250954)) (.spT (.spC (.spT (.lf 9662911 9662911) (.lf 11294208 12251005)) (.spT (.lf 9237742 10018583) (.lf 11261248 12218046))) (.lf 20200444 20200444)))) (.spC (.spC (.spT (.spC (.spT (.lf 9224200 9995570) (.lf 11244739 12191808)) (.spT (.lf 9197255 9974613) (.lf 11211892 12164436))) (.lf 20150877 20150877)) (.spT (.spC (.spT (.lf 9157449 9928768) (.lf 11190010 12136172)) (.spT (.lf 9139581 9905782) (.lf 11168176 12108880))) (.lf 20102229 20102229))) (.spC (.spT (.spC (.spT (.lf 9095554 9861434) (.lf 11140965 12080923)) (.spT (.lf 9077789 9838569) (.lf 11119205 12053723))) (.lf 20054476 20054476)) (.spT (.spC (.spT (.spC (.lf 9055661 9815964) (.lf 9055661 9815964)) (.lf 11092101 12025719)) (.spT (.spC (.lf 9033520 9794247) (.spT (.lf 8355272 8355272) (.lf 9033520 9789836))) (.lf 11064981 11998598))) (.lf 20007598 20007598)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩) (by decide +kernel) c4_B1a_sub_6_p0 c4_B1a_sub_6_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩) (by decide +kernel) c4_B1a_sub_6_p2 c4_B1a_sub_6_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩) (by decide +kernel) c4_B1a_sub_6_p4 c4_B1a_sub_6_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩) (by decide +kernel) c4_B1a_sub_6_p6 c4_B1a_sub_6_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩) (by decide +kernel) c4_B1a_sub_6_p8 c4_B1a_sub_6_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩) (by decide +kernel) c4_B1a_sub_6_p10 c4_B1a_sub_6_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩) (by decide +kernel) c4_B1a_sub_6_p12 c4_B1a_sub_6_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩) (by decide +kernel) c4_B1a_sub_6_p14 c4_B1a_sub_6_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11621313 11621313) (.lf 13114741 14283990)) (.spT (.lf 11574698 11574698) (.lf 13076431 14232911))) (.lf 21997371 21997371)) (.spT (.spC (.spT (.lf 11528583 11528583) (.lf 13025501 14181300)) (.spT (.lf 11482960 11482960) (.lf 12987414 14136866))) (.lf 21910404 21910404))) (.spC (.spT (.spC (.spT (.lf 11437820 11437820) (.lf 12949365 14086097)) (.spT (.lf 11393156 11393156) (.lf 12911464 14048196))) (.lf 21825429 21825429)) (.spT (.spC (.spT (.lf 11348960 11348960) (.lf 12858109 13999755)) (.spT (.lf 11305225 11305225) (.lf 12820549 13949675))) (.lf 21742384 21742384)))) (.spC (.spC (.spT (.spC (.spT (.lf 11261944 11261944) (.lf 12782922 13910447)) (.spT (.lf 11219110 11219110) (.lf 12739316 13860611))) (.lf 21661207 21661207)) (.spT (.spC (.spT (.lf 11176716 11176716) (.lf 12708290 13821296)) (.spT (.lf 11134755 11134755) (.lf 12658696 13771702))) (.lf 21581840 21581840))) (.spC (.spT (.spC (.spT (.lf 11093220 11093220) (.lf 12624454 13730920)) (.spT (.lf 11052105 11052105) (.lf 12587612 13694078))) (.lf 21504228 21504228)) (.spT (.spC (.spT (.lf 11011405 11011405) (.lf 12544657 13644637)) (.spT (.lf 10971111 10971111) (.lf 12507977 13601844))) (.lf 21428316 21428316))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10931219 10931219) (.lf 12472470 13562219)) (.spT (.lf 10891723 10891723) (.lf 12435965 13519630))) (.lf 21354053 21354053)) (.spT (.spC (.spT (.lf 10852616 10852616) (.lf 12399603 13480841)) (.spT (.lf 10813893 10813893) (.lf 12363240 13438418))) (.lf 21281388 21281388))) (.spC (.spT (.spC (.spT (.lf 10775548 10775548) (.lf 12323546 13396271)) (.spT (.lf 10737576 10737576) (.lf 12287512 13360237))) (.lf 21210276 21210276)) (.spT (.spC (.spT (.lf 10699971 10699971) (.lf 12263548 13326065)) (.spT (.lf 10662728 10662728) (.lf 12221714 13284230))) (.lf 21140669 21140669)))) (.spC (.spC (.spT (.spC (.spT (.lf 10625841 10625841) (.lf 12187926 13247824)) (.spT (.lf 10589307 10589307) (.lf 12152393 13206368))) (.lf 21072525 21072525)) (.spT (.spC (.spT (.lf 10553119 10553119) (.lf 12116813 13166314)) (.spT (.lf 10517272 10517272) (.lf 12081419 13130919))) (.lf 21005800 21005800))) (.spC (.spT (.spC (.spT (.lf 10481763 10481763) (.lf 12057822 13100898)) (.spT (.lf 10446586 10446586) (.lf 12022565 13059765))) (.lf 20940454 20940454)) (.spT (.spC (.spT (.lf 10411736 10411736) (.lf 11987400 13024077)) (.spT (.lf 10377209 10377209) (.lf 11952281 12988957))) (.lf 20876447 20876447)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10343001 10343001) (.lf 11923691 12954005)) (.spT (.lf 10309107 10309107) (.lf 11894538 12919022))) (.lf 20813744 20813744)) (.spT (.spC (.spT (.lf 10275523 10275523) (.lf 11867344 12879692)) (.spT (.lf 10242244 10242244) (.lf 11832678 12850804))) (.lf 20752305 20752305))) (.spC (.spT (.spC (.spT (.lf 10209267 10209267) (.lf 11803840 12815515)) (.spT (.lf 10176587 10176587) (.lf 11769292 12780968))) (.lf 20692098 20692098)) (.spT (.spC (.spT (.lf 10144201 10144201) (.lf 11740614 12746009)) (.spT (.lf 10112104 10112104) (.lf 11711937 12711596))) (.lf 20633089 20633089)))) (.spC (.spC (.spT (.spC (.spT (.lf 10080292 10080292) (.lf 11678990 12680154)) (.spT (.lf 10048763 10048763) (.lf 11650560 12646038))) (.lf 20575244 20575244)) (.spT (.spC (.spT (.lf 10017511 10017511) (.lf 11622130 12616827)) (.spT (.lf 9986534 9986534) (.lf 11593811 12582845))) (.lf 20518532 20518532))) (.spC (.spT (.spC (.spT (.lf 9955828 9955828) (.lf 11565560 12553891)) (.spT (.lf 9925389 9925389) (.lf 11537338 12520024))) (.lf 20462924 20462924)) (.spT (.spC (.spT (.lf 9895213 9895213) (.lf 11509231 12489076)) (.spT (.lf 9865299 9865299) (.lf 11481091 12460936))) (.lf 20408389 20408389))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9835641 9835641) (.lf 11454593 12430398)) (.spT (.lf 9806237 9806237) (.lf 11426710 12396938))) (.lf 20354901 20354901)) (.spT (.spC (.spT (.lf 9777083 9777083) (.lf 11393268 12368326)) (.spT (.lf 9748177 9748177) (.lf 11371038 12340538))) (.lf 20302432 20302432))) (.spC (.spT (.spC (.spT (.lf 9719515 9719515) (.lf 11343892 12306952)) (.spT (.lf 9691094 9691094) (.lf 11321843 12284903))) (.lf 20250954 20250954)) (.spT (.spC (.spT (.lf 9662911 9662911) (.lf 11294208 12251005)) (.spT (.lf 9237742 10018583) (.lf 11261248 12218046))) (.lf 20200444 20200444)))) (.spC (.spC (.spT (.spC (.spT (.lf 9224200 9995570) (.lf 11244739 12191808)) (.spT (.lf 9197255 9974613) (.lf 11211892 12164436))) (.lf 20150877 20150877)) (.spT (.spC (.spT (.lf 9157449 9928768) (.lf 11190010 12136172)) (.spT (.lf 9139581 9905782) (.lf 11168176 12108880))) (.lf 20102229 20102229))) (.spC (.spT (.spC (.spT (.lf 9095554 9861434) (.lf 11140965 12080923)) (.spT (.lf 9077789 9838569) (.lf 11119205 12053723))) (.lf 20054476 20054476)) (.spT (.spC (.spT (.spC (.lf 9055661 9815964) (.lf 9055661 9815964)) (.lf 11092101 12025719)) (.spT (.spC (.lf 9033520 9794247) (.spT (.lf 8355272 8355272) (.lf 9033520 9789836))) (.lf 11064981 11998598))) (.lf 20007598 20007598)))))) = true) :=
  ⟨c4_B1a_sub_5, c4_B1a_sub_6⟩
