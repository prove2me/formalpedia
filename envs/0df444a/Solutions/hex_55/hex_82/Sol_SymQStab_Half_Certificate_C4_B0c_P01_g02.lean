-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P01_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:32:18.185464+00:00
-- url     : https://prove2.me/submissions/7b41b9bf-fe0f-4a44-ba08-eb76c5d90a5a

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_25_p0 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8812463 8812463) (.lf 9769381 10076103)) (.spT (.lf 8798993 8798993) (.lf 9755091 10061814))) (.lf 14363496 14363496)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_25_p1 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8785577 8785577) (.lf 9745509 10052874)) (.spT (.lf 8772214 8772214) (.lf 9731247 10038612))) (.lf 14339267 14339267)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_25_p2 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18809716 18809716) (.lf 20673244 21382679)) (.spT (.lf 18787569 18787569) (.lf 20653095 21362529))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_25_p3 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8758905 8758905) (.lf 9717312 10022964)) (.spT (.lf 8745648 8745648) (.lf 9703085 10008737))) (.lf 14315247 14315247)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_25_p4 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8732443 8732443) (.lf 9689389 9997765)) (.spT (.lf 8719291 8719291) (.lf 9679936 9983585))) (.lf 14291433 14291433)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_25_p5 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18765628 18765628) (.lf 20636091 21345241)) (.spT (.lf 18743891 18743891) (.lf 20615929 21325079))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_25_p6 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8706191 8706191) (.lf 9665780 9970094)) (.spT (.lf 8693142 8693142) (.lf 9656354 9955956))) (.lf 14267823 14267823)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_25_p7 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8680144 8680144) (.lf 9641856 9943104)) (.spT (.lf 8667197 8667197) (.lf 9627712 9928960))) (.lf 14244415 14244415)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_25_p8 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18722354 18722354) (.lf 20588668 21297422)) (.spT (.lf 18701016 18701016) (.lf 20578586 21277256))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_25_p9 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8654301 8654301) (.lf 9618753 9917883)) (.spT (.lf 8641455 8641455) (.lf 9609360 9903793))) (.lf 14221206 14221206)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_25_p10 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8628659 8628659) (.lf 9595393 9894739)) (.spT (.lf 8615913 8615913) (.lf 9581344 9876007))) (.lf 14198194 14198194)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_25_p11 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18679874 18679874) (.lf 20558568 21259004)) (.spT (.lf 18658926 18658926) (.lf 20538452 21238888))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_25 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8812463 8812463) (.lf 9769381 10076103)) (.spT (.lf 8798993 8798993) (.lf 9755091 10061814))) (.lf 14363496 14363496)) (.spT (.spC (.spT (.lf 8785577 8785577) (.lf 9745509 10052874)) (.spT (.lf 8772214 8772214) (.lf 9731247 10038612))) (.lf 14339267 14339267))) (.spC (.spT (.lf 18809716 18809716) (.lf 20673244 21382679)) (.spT (.lf 18787569 18787569) (.lf 20653095 21362529)))) (.spT (.spC (.spT (.spC (.spT (.lf 8758905 8758905) (.lf 9717312 10022964)) (.spT (.lf 8745648 8745648) (.lf 9703085 10008737))) (.lf 14315247 14315247)) (.spT (.spC (.spT (.lf 8732443 8732443) (.lf 9689389 9997765)) (.spT (.lf 8719291 8719291) (.lf 9679936 9983585))) (.lf 14291433 14291433))) (.spC (.spT (.lf 18765628 18765628) (.lf 20636091 21345241)) (.spT (.lf 18743891 18743891) (.lf 20615929 21325079))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8706191 8706191) (.lf 9665780 9970094)) (.spT (.lf 8693142 8693142) (.lf 9656354 9955956))) (.lf 14267823 14267823)) (.spT (.spC (.spT (.lf 8680144 8680144) (.lf 9641856 9943104)) (.spT (.lf 8667197 8667197) (.lf 9627712 9928960))) (.lf 14244415 14244415))) (.spC (.spT (.lf 18722354 18722354) (.lf 20588668 21297422)) (.spT (.lf 18701016 18701016) (.lf 20578586 21277256)))) (.spT (.spC (.spT (.spC (.spT (.lf 8654301 8654301) (.lf 9618753 9917883)) (.spT (.lf 8641455 8641455) (.lf 9609360 9903793))) (.lf 14221206 14221206)) (.spT (.spC (.spT (.lf 8628659 8628659) (.lf 9595393 9894739)) (.spT (.lf 8615913 8615913) (.lf 9581344 9876007))) (.lf 14198194 14198194))) (.spC (.spT (.lf 18679874 18679874) (.lf 20558568 21259004)) (.spT (.lf 18658926 18658926) (.lf 20538452 21238888)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩) (by decide +kernel) c4_B0c_sub_25_p0 c4_B0c_sub_25_p1) c4_B0c_sub_25_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩) (by decide +kernel) c4_B0c_sub_25_p3 c4_B0c_sub_25_p4) c4_B0c_sub_25_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩) (by decide +kernel) c4_B0c_sub_25_p6 c4_B0c_sub_25_p7) c4_B0c_sub_25_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩) (by decide +kernel) c4_B0c_sub_25_p9 c4_B0c_sub_25_p10) c4_B0c_sub_25_p11)))

private theorem c4_B0c_sub_26_p0 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34827985 34827985) (.lf 38177769 39834008)) (.spT (.lf 34653784 34653784) (.lf 38010323 39647956))) (.spC (.spT (.lf 34485586 34485586) (.lf 37843528 39481161)) (.spT (.lf 34323114 34323114) (.lf 37714432 39333623)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_26_p1 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34166105 34166105) (.lf 37567959 39168716)) (.spT (.lf 34014312 34014312) (.lf 37421496 39003944))) (.spC (.spT (.lf 33867503 33867503) (.lf 37275700 38858157)) (.spT (.lf 33725459 33725459) (.lf 37148479 38712762)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_26_p2 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33587975 33587975) (.lf 37020896 38585218)) (.spT (.lf 33454856 33454856) (.lf 36912595 38458867))) (.spC (.spT (.lf 33325918 33325918) (.lf 36768651 38332850)) (.spT (.lf 33200988 33200988) (.lf 36661035 38189362)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_26_p3 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33079902 33079902) (.lf 36554096 38082213)) (.spT (.lf 32962503 32962503) (.lf 36447160 37957455))) (.spC (.spT (.lf 32848645 32848645) (.lf 36340537 37850832)) (.spT (.lf 32738189 32738189) (.lf 36251945 37744521)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_26_p4 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32631001 32631001) (.lf 36136805 37629669)) (.spT (.lf 32526956 32526956) (.lf 36048709 37541573))) (.spC (.spT (.lf 32425935 32425935) (.lf 35943167 37435927)) (.spT (.lf 32327825 32327825) (.lf 35873034 37330728)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_26_p5 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32232517 32232517) (.lf 35785962 37243520)) (.spT (.lf 32139908 32139908) (.lf 35698722 37138832))) (.spC (.spT (.lf 32049902 32049902) (.lf 35594204 37051762)) (.spT (.lf 31962403 31962403) (.lf 35542115 36964946)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_26_p6 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31877325 31877325) (.lf 35455962 36879030)) (.spT (.lf 31794582 31794582) (.lf 35386780 36809848))) (.spC (.spT (.lf 31714093 31714093) (.lf 35300504 36723538)) (.spT (.lf 31635780 31635780) (.lf 35248819 36654625)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_26_p7 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31559571 31559571) (.lf 35163164 36569003)) (.spT (.lf 31485394 31485394) (.lf 35094553 36500392))) (.spC (.spT (.lf 31413182 31413182) (.lf 35043153 36431865)) (.spT (.lf 31342871 31342871) (.lf 34974776 36363488)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_26 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 34827985 34827985) (.lf 38177769 39834008)) (.spT (.lf 34653784 34653784) (.lf 38010323 39647956))) (.spC (.spT (.lf 34485586 34485586) (.lf 37843528 39481161)) (.spT (.lf 34323114 34323114) (.lf 37714432 39333623)))) (.spC (.spC (.spT (.lf 34166105 34166105) (.lf 37567959 39168716)) (.spT (.lf 34014312 34014312) (.lf 37421496 39003944))) (.spC (.spT (.lf 33867503 33867503) (.lf 37275700 38858157)) (.spT (.lf 33725459 33725459) (.lf 37148479 38712762))))) (.spC (.spC (.spC (.spT (.lf 33587975 33587975) (.lf 37020896 38585218)) (.spT (.lf 33454856 33454856) (.lf 36912595 38458867))) (.spC (.spT (.lf 33325918 33325918) (.lf 36768651 38332850)) (.spT (.lf 33200988 33200988) (.lf 36661035 38189362)))) (.spC (.spC (.spT (.lf 33079902 33079902) (.lf 36554096 38082213)) (.spT (.lf 32962503 32962503) (.lf 36447160 37957455))) (.spC (.spT (.lf 32848645 32848645) (.lf 36340537 37850832)) (.spT (.lf 32738189 32738189) (.lf 36251945 37744521)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32631001 32631001) (.lf 36136805 37629669)) (.spT (.lf 32526956 32526956) (.lf 36048709 37541573))) (.spC (.spT (.lf 32425935 32425935) (.lf 35943167 37435927)) (.spT (.lf 32327825 32327825) (.lf 35873034 37330728)))) (.spC (.spC (.spT (.lf 32232517 32232517) (.lf 35785962 37243520)) (.spT (.lf 32139908 32139908) (.lf 35698722 37138832))) (.spC (.spT (.lf 32049902 32049902) (.lf 35594204 37051762)) (.spT (.lf 31962403 31962403) (.lf 35542115 36964946))))) (.spC (.spC (.spC (.spT (.lf 31877325 31877325) (.lf 35455962 36879030)) (.spT (.lf 31794582 31794582) (.lf 35386780 36809848))) (.spC (.spT (.lf 31714093 31714093) (.lf 35300504 36723538)) (.spT (.lf 31635780 31635780) (.lf 35248819 36654625)))) (.spC (.spC (.spT (.lf 31559571 31559571) (.lf 35163164 36569003)) (.spT (.lf 31485394 31485394) (.lf 35094553 36500392))) (.spC (.spT (.lf 31413182 31413182) (.lf 35043153 36431865)) (.spT (.lf 31342871 31342871) (.lf 34974776 36363488))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) c4_B0c_sub_26_p0 c4_B0c_sub_26_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) c4_B0c_sub_26_p2 c4_B0c_sub_26_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) c4_B0c_sub_26_p4 c4_B0c_sub_26_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) c4_B0c_sub_26_p6 c4_B0c_sub_26_p7)))

private theorem c4_B0c_sub_27_p0 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31274398 31274398) (.lf 34905682 36296954)) (.spT (.lf 31207705 31207705) (.lf 34854576 36228812))) (.spC (.spT (.lf 31142735 31142735) (.lf 34786608 36160845)) (.spT (.lf 31079433 31079433) (.lf 34735676 36109913)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_27_p1 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31017748 31017748) (.lf 34684851 36042119)) (.spT (.lf 30957628 30957628) (.lf 34634093 35991360))) (.spC (.spT (.lf 30899027 30899027) (.lf 34583335 35923749)) (.spT (.lf 30841899 30841899) (.lf 34532725 35873139)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_27_p2 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30786198 30786198) (.lf 34482243 35822591)) (.spT (.lf 30731882 30731882) (.lf 34431781 35772129))) (.spC (.spT (.lf 30678911 30678911) (.lf 34381442 35721782)) (.spT (.lf 30627245 30627245) (.lf 34347883 35671443)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_27_p3 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30576846 30576846) (.lf 34297462 35621088)) (.spT (.lf 30527678 30527678) (.lf 34247246 35570872))) (.spC (.spT (.lf 30479706 30479706) (.lf 34213891 35520811)) (.spT (.lf 30432896 30432896) (.lf 34180496 35487415)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_27_p4 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30387215 30387215) (.lf 34132002 35438920)) (.spT (.lf 30342633 30342633) (.lf 34098686 35405604))) (.spC (.spT (.lf 30299118 30299118) (.lf 34048794 35355711)) (.spT (.lf 30256642 30256642) (.lf 34015559 35322477)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_27_p5 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30215177 30215177) (.lf 33982227 35272536)) (.spT (.lf 30174695 30174695) (.lf 33949058 35239366))) (.spC (.spT (.lf 30135171 30135171) (.lf 33915953 35206261)) (.spT (.lf 30096578 30096578) (.lf 33882848 35173156)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_27_p6 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30058893 30058893) (.lf 33850129 35123861)) (.spT (.lf 30022093 30022093) (.lf 33817088 35090820))) (.spC (.spT (.lf 29986153 29986153) (.lf 33784080 35057812)) (.spT (.lf 29951052 29951052) (.lf 33767592 35024835)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_27_p7 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29916770 29916770) (.lf 33734600 34991851)) (.spT (.lf 29883284 29883284) (.lf 33701672 34958923))) (.spC (.spT (.lf 29850576 29850576) (.lf 33685232 34942483)) (.spT (.lf 29818626 29818626) (.lf 33652352 34909604)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_27 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 31274398 31274398) (.lf 34905682 36296954)) (.spT (.lf 31207705 31207705) (.lf 34854576 36228812))) (.spC (.spT (.lf 31142735 31142735) (.lf 34786608 36160845)) (.spT (.lf 31079433 31079433) (.lf 34735676 36109913)))) (.spC (.spC (.spT (.lf 31017748 31017748) (.lf 34684851 36042119)) (.spT (.lf 30957628 30957628) (.lf 34634093 35991360))) (.spC (.spT (.lf 30899027 30899027) (.lf 34583335 35923749)) (.spT (.lf 30841899 30841899) (.lf 34532725 35873139))))) (.spC (.spC (.spC (.spT (.lf 30786198 30786198) (.lf 34482243 35822591)) (.spT (.lf 30731882 30731882) (.lf 34431781 35772129))) (.spC (.spT (.lf 30678911 30678911) (.lf 34381442 35721782)) (.spT (.lf 30627245 30627245) (.lf 34347883 35671443)))) (.spC (.spC (.spT (.lf 30576846 30576846) (.lf 34297462 35621088)) (.spT (.lf 30527678 30527678) (.lf 34247246 35570872))) (.spC (.spT (.lf 30479706 30479706) (.lf 34213891 35520811)) (.spT (.lf 30432896 30432896) (.lf 34180496 35487415)))))) (.spC (.spC (.spC (.spC (.spT (.lf 30387215 30387215) (.lf 34132002 35438920)) (.spT (.lf 30342633 30342633) (.lf 34098686 35405604))) (.spC (.spT (.lf 30299118 30299118) (.lf 34048794 35355711)) (.spT (.lf 30256642 30256642) (.lf 34015559 35322477)))) (.spC (.spC (.spT (.lf 30215177 30215177) (.lf 33982227 35272536)) (.spT (.lf 30174695 30174695) (.lf 33949058 35239366))) (.spC (.spT (.lf 30135171 30135171) (.lf 33915953 35206261)) (.spT (.lf 30096578 30096578) (.lf 33882848 35173156))))) (.spC (.spC (.spC (.spT (.lf 30058893 30058893) (.lf 33850129 35123861)) (.spT (.lf 30022093 30022093) (.lf 33817088 35090820))) (.spC (.spT (.lf 29986153 29986153) (.lf 33784080 35057812)) (.spT (.lf 29951052 29951052) (.lf 33767592 35024835)))) (.spC (.spC (.spT (.lf 29916770 29916770) (.lf 33734600 34991851)) (.spT (.lf 29883284 29883284) (.lf 33701672 34958923))) (.spC (.spT (.lf 29850576 29850576) (.lf 33685232 34942483)) (.spT (.lf 29818626 29818626) (.lf 33652352 34909604))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) c4_B0c_sub_27_p0 c4_B0c_sub_27_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) c4_B0c_sub_27_p2 c4_B0c_sub_27_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) c4_B0c_sub_27_p4 c4_B0c_sub_27_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) c4_B0c_sub_27_p6 c4_B0c_sub_27_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8812463 8812463) (.lf 9769381 10076103)) (.spT (.lf 8798993 8798993) (.lf 9755091 10061814))) (.lf 14363496 14363496)) (.spT (.spC (.spT (.lf 8785577 8785577) (.lf 9745509 10052874)) (.spT (.lf 8772214 8772214) (.lf 9731247 10038612))) (.lf 14339267 14339267))) (.spC (.spT (.lf 18809716 18809716) (.lf 20673244 21382679)) (.spT (.lf 18787569 18787569) (.lf 20653095 21362529)))) (.spT (.spC (.spT (.spC (.spT (.lf 8758905 8758905) (.lf 9717312 10022964)) (.spT (.lf 8745648 8745648) (.lf 9703085 10008737))) (.lf 14315247 14315247)) (.spT (.spC (.spT (.lf 8732443 8732443) (.lf 9689389 9997765)) (.spT (.lf 8719291 8719291) (.lf 9679936 9983585))) (.lf 14291433 14291433))) (.spC (.spT (.lf 18765628 18765628) (.lf 20636091 21345241)) (.spT (.lf 18743891 18743891) (.lf 20615929 21325079))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8706191 8706191) (.lf 9665780 9970094)) (.spT (.lf 8693142 8693142) (.lf 9656354 9955956))) (.lf 14267823 14267823)) (.spT (.spC (.spT (.lf 8680144 8680144) (.lf 9641856 9943104)) (.spT (.lf 8667197 8667197) (.lf 9627712 9928960))) (.lf 14244415 14244415))) (.spC (.spT (.lf 18722354 18722354) (.lf 20588668 21297422)) (.spT (.lf 18701016 18701016) (.lf 20578586 21277256)))) (.spT (.spC (.spT (.spC (.spT (.lf 8654301 8654301) (.lf 9618753 9917883)) (.spT (.lf 8641455 8641455) (.lf 9609360 9903793))) (.lf 14221206 14221206)) (.spT (.spC (.spT (.lf 8628659 8628659) (.lf 9595393 9894739)) (.spT (.lf 8615913 8615913) (.lf 9581344 9876007))) (.lf 14198194 14198194))) (.spC (.spT (.lf 18679874 18679874) (.lf 20558568 21259004)) (.spT (.lf 18658926 18658926) (.lf 20538452 21238888)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 34827985 34827985) (.lf 38177769 39834008)) (.spT (.lf 34653784 34653784) (.lf 38010323 39647956))) (.spC (.spT (.lf 34485586 34485586) (.lf 37843528 39481161)) (.spT (.lf 34323114 34323114) (.lf 37714432 39333623)))) (.spC (.spC (.spT (.lf 34166105 34166105) (.lf 37567959 39168716)) (.spT (.lf 34014312 34014312) (.lf 37421496 39003944))) (.spC (.spT (.lf 33867503 33867503) (.lf 37275700 38858157)) (.spT (.lf 33725459 33725459) (.lf 37148479 38712762))))) (.spC (.spC (.spC (.spT (.lf 33587975 33587975) (.lf 37020896 38585218)) (.spT (.lf 33454856 33454856) (.lf 36912595 38458867))) (.spC (.spT (.lf 33325918 33325918) (.lf 36768651 38332850)) (.spT (.lf 33200988 33200988) (.lf 36661035 38189362)))) (.spC (.spC (.spT (.lf 33079902 33079902) (.lf 36554096 38082213)) (.spT (.lf 32962503 32962503) (.lf 36447160 37957455))) (.spC (.spT (.lf 32848645 32848645) (.lf 36340537 37850832)) (.spT (.lf 32738189 32738189) (.lf 36251945 37744521)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32631001 32631001) (.lf 36136805 37629669)) (.spT (.lf 32526956 32526956) (.lf 36048709 37541573))) (.spC (.spT (.lf 32425935 32425935) (.lf 35943167 37435927)) (.spT (.lf 32327825 32327825) (.lf 35873034 37330728)))) (.spC (.spC (.spT (.lf 32232517 32232517) (.lf 35785962 37243520)) (.spT (.lf 32139908 32139908) (.lf 35698722 37138832))) (.spC (.spT (.lf 32049902 32049902) (.lf 35594204 37051762)) (.spT (.lf 31962403 31962403) (.lf 35542115 36964946))))) (.spC (.spC (.spC (.spT (.lf 31877325 31877325) (.lf 35455962 36879030)) (.spT (.lf 31794582 31794582) (.lf 35386780 36809848))) (.spC (.spT (.lf 31714093 31714093) (.lf 35300504 36723538)) (.spT (.lf 31635780 31635780) (.lf 35248819 36654625)))) (.spC (.spC (.spT (.lf 31559571 31559571) (.lf 35163164 36569003)) (.spT (.lf 31485394 31485394) (.lf 35094553 36500392))) (.spC (.spT (.lf 31413182 31413182) (.lf 35043153 36431865)) (.spT (.lf 31342871 31342871) (.lf 34974776 36363488))))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 31274398 31274398) (.lf 34905682 36296954)) (.spT (.lf 31207705 31207705) (.lf 34854576 36228812))) (.spC (.spT (.lf 31142735 31142735) (.lf 34786608 36160845)) (.spT (.lf 31079433 31079433) (.lf 34735676 36109913)))) (.spC (.spC (.spT (.lf 31017748 31017748) (.lf 34684851 36042119)) (.spT (.lf 30957628 30957628) (.lf 34634093 35991360))) (.spC (.spT (.lf 30899027 30899027) (.lf 34583335 35923749)) (.spT (.lf 30841899 30841899) (.lf 34532725 35873139))))) (.spC (.spC (.spC (.spT (.lf 30786198 30786198) (.lf 34482243 35822591)) (.spT (.lf 30731882 30731882) (.lf 34431781 35772129))) (.spC (.spT (.lf 30678911 30678911) (.lf 34381442 35721782)) (.spT (.lf 30627245 30627245) (.lf 34347883 35671443)))) (.spC (.spC (.spT (.lf 30576846 30576846) (.lf 34297462 35621088)) (.spT (.lf 30527678 30527678) (.lf 34247246 35570872))) (.spC (.spT (.lf 30479706 30479706) (.lf 34213891 35520811)) (.spT (.lf 30432896 30432896) (.lf 34180496 35487415)))))) (.spC (.spC (.spC (.spC (.spT (.lf 30387215 30387215) (.lf 34132002 35438920)) (.spT (.lf 30342633 30342633) (.lf 34098686 35405604))) (.spC (.spT (.lf 30299118 30299118) (.lf 34048794 35355711)) (.spT (.lf 30256642 30256642) (.lf 34015559 35322477)))) (.spC (.spC (.spT (.lf 30215177 30215177) (.lf 33982227 35272536)) (.spT (.lf 30174695 30174695) (.lf 33949058 35239366))) (.spC (.spT (.lf 30135171 30135171) (.lf 33915953 35206261)) (.spT (.lf 30096578 30096578) (.lf 33882848 35173156))))) (.spC (.spC (.spC (.spT (.lf 30058893 30058893) (.lf 33850129 35123861)) (.spT (.lf 30022093 30022093) (.lf 33817088 35090820))) (.spC (.spT (.lf 29986153 29986153) (.lf 33784080 35057812)) (.spT (.lf 29951052 29951052) (.lf 33767592 35024835)))) (.spC (.spC (.spT (.lf 29916770 29916770) (.lf 33734600 34991851)) (.spT (.lf 29883284 29883284) (.lf 33701672 34958923))) (.spC (.spT (.lf 29850576 29850576) (.lf 33685232 34942483)) (.spT (.lf 29818626 29818626) (.lf 33652352 34909604))))))) = true) :=
  ⟨c4_B0c_sub_25, c4_B0c_sub_26, c4_B0c_sub_27⟩
