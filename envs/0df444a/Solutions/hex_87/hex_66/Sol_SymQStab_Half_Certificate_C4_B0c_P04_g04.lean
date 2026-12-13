-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P04_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:16:53.048831+00:00
-- url     : https://prove2.me/submissions/ebffe9c5-46a7-4ee7-9705-a214c3c82286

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

private theorem c4_B0c_sub_77_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.lf 61710006 64144478) (.spT (.lf 57999824 57999824) (.lf 61740138 64084214))) (.lf 82563429 82563429)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_77_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57937263 57937263) (.lf 61710006 64035567)) (.spT (.lf 57878895 57878895) (.lf 61649772 63975332))) (.lf 82562278 82562278)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_77_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57824526 57824526) (.lf 61630760 63951753)) (.spT (.lf 57773974 57773974) (.lf 61570691 63891684))) (.lf 82575841 82575841)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_77_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57727066 57727066) (.lf 61570691 63856893)) (.spT (.lf 57683641 57683641) (.lf 61540657 63826859))) (.lf 82602735 82602735)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_77_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57643545 57643545) (.lf 61510608 63796827)) (.spT (.lf 57606634 57606634) (.lf 61480573 63736758))) (.lf 82641733 82641733)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_77_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57572771 57572771) (.lf 61480573 63736758)) (.spT (.lf 57541828 57541828) (.lf 61450539 63706723))) (.lf 82691748 82691748)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_77_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57513682 57513682) (.lf 61420460 63671629)) (.spT (.lf 57488218 57488218) (.lf 61420460 63671629))) (.lf 82751811 82751811)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_77_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57465326 57465326) (.lf 61450451 63666569)) (.spT (.lf 57444903 57444903) (.lf 61390323 63606441))) (.lf 82821056 82821056)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_77_p8 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57426848 57426848) (.lf 61411539 63616749)) (.spT (.lf 57411070 57411070) (.lf 61411539 63616749))) (.lf 82898707 82898707)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_77_p9 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57397479 57397479) (.lf 61411568 63616531)) (.spT (.lf 57385991 57385991) (.lf 61411568 63616531))) (.lf 82984067 82984067)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_77_p10 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57376525 57376525) (.lf 61411597 63591546)) (.spT (.lf 57369004 57369004) (.lf 61411597 63591546))) (.lf 83076511 83076511)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_77_p11 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57363357 57363357) (.lf 61441583 63616151)) (.spT (.lf 57359513 57359513) (.lf 61441583 63616151))) (.lf 83175472 83175472)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_77_p12 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57357407 57357407) (.lf 61471570 63615600)) (.spT (.lf 57356975 57356975) (.lf 61471570 63615600))) (.lf 83280440 83280440)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_77_p13 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57358157 57358157) (.lf 61481803 63615161)) (.spT (.lf 57360895 57360895) (.lf 61481803 63645167))) (.lf 83390949 83390949)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_77_p14 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57365136 57365136) (.lf 61511838 63639721)) (.spT (.lf 57370826 57370826) (.lf 61541873 63669756))) (.lf 83506581 83506581)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_77_p15 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57377915 57377915) (.lf 61571937 63679353)) (.spT (.lf 57386355 57386355) (.lf 61571937 63679353))) (.lf 83626953 83626953)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_77 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 61710006 64144478) (.spT (.lf 57999824 57999824) (.lf 61740138 64084214))) (.lf 82563429 82563429)) (.spT (.spC (.spT (.lf 57937263 57937263) (.lf 61710006 64035567)) (.spT (.lf 57878895 57878895) (.lf 61649772 63975332))) (.lf 82562278 82562278))) (.spC (.spT (.spC (.spT (.lf 57824526 57824526) (.lf 61630760 63951753)) (.spT (.lf 57773974 57773974) (.lf 61570691 63891684))) (.lf 82575841 82575841)) (.spT (.spC (.spT (.lf 57727066 57727066) (.lf 61570691 63856893)) (.spT (.lf 57683641 57683641) (.lf 61540657 63826859))) (.lf 82602735 82602735)))) (.spC (.spC (.spT (.spC (.spT (.lf 57643545 57643545) (.lf 61510608 63796827)) (.spT (.lf 57606634 57606634) (.lf 61480573 63736758))) (.lf 82641733 82641733)) (.spT (.spC (.spT (.lf 57572771 57572771) (.lf 61480573 63736758)) (.spT (.lf 57541828 57541828) (.lf 61450539 63706723))) (.lf 82691748 82691748))) (.spC (.spT (.spC (.spT (.lf 57513682 57513682) (.lf 61420460 63671629)) (.spT (.lf 57488218 57488218) (.lf 61420460 63671629))) (.lf 82751811 82751811)) (.spT (.spC (.spT (.lf 57465326 57465326) (.lf 61450451 63666569)) (.spT (.lf 57444903 57444903) (.lf 61390323 63606441))) (.lf 82821056 82821056))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57426848 57426848) (.lf 61411539 63616749)) (.spT (.lf 57411070 57411070) (.lf 61411539 63616749))) (.lf 82898707 82898707)) (.spT (.spC (.spT (.lf 57397479 57397479) (.lf 61411568 63616531)) (.spT (.lf 57385991 57385991) (.lf 61411568 63616531))) (.lf 82984067 82984067))) (.spC (.spT (.spC (.spT (.lf 57376525 57376525) (.lf 61411597 63591546)) (.spT (.lf 57369004 57369004) (.lf 61411597 63591546))) (.lf 83076511 83076511)) (.spT (.spC (.spT (.lf 57363357 57363357) (.lf 61441583 63616151)) (.spT (.lf 57359513 57359513) (.lf 61441583 63616151))) (.lf 83175472 83175472)))) (.spC (.spC (.spT (.spC (.spT (.lf 57357407 57357407) (.lf 61471570 63615600)) (.spT (.lf 57356975 57356975) (.lf 61471570 63615600))) (.lf 83280440 83280440)) (.spT (.spC (.spT (.lf 57358157 57358157) (.lf 61481803 63615161)) (.spT (.lf 57360895 57360895) (.lf 61481803 63645167))) (.lf 83390949 83390949))) (.spC (.spT (.spC (.spT (.lf 57365136 57365136) (.lf 61511838 63639721)) (.spT (.lf 57370826 57370826) (.lf 61541873 63669756))) (.lf 83506581 83506581)) (.spT (.spC (.spT (.lf 57377915 57377915) (.lf 61571937 63679353)) (.spT (.lf 57386355 57386355) (.lf 61571937 63679353))) (.lf 83626953 83626953)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩) (by decide +kernel) c4_B0c_sub_77_p0 c4_B0c_sub_77_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩) (by decide +kernel) c4_B0c_sub_77_p2 c4_B0c_sub_77_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩) (by decide +kernel) c4_B0c_sub_77_p4 c4_B0c_sub_77_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩) (by decide +kernel) c4_B0c_sub_77_p6 c4_B0c_sub_77_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) c4_B0c_sub_77_p8 c4_B0c_sub_77_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) c4_B0c_sub_77_p10 c4_B0c_sub_77_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) c4_B0c_sub_77_p12 c4_B0c_sub_77_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) c4_B0c_sub_77_p14 c4_B0c_sub_77_p15))))

private theorem c4_B0c_sub_78_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57396101 57396101) (.lf 61578099 63686111)) (.spT (.lf 57407109 57407109) (.lf 61638175 63746187))) (.lf 83751716 83751716)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_78_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57419335 57419335) (.lf 61638307 63740518)) (.spT (.lf 57432741 57432741) (.lf 61668389 63740518))) (.lf 83880551 83880551)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_78_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57447288 57447288) (.lf 61698530 63800211)) (.spT (.lf 57462938 57462938) (.lf 61728642 63830323))) (.lf 84013169 84013169)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_78_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57479656 57479656) (.lf 61758797 63829630)) (.spT (.lf 57497409 57497409) (.lf 61788953 63859785))) (.lf 84149303 84149303)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_78_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57516162 57516162) (.lf 61819095 63889172)) (.spT (.lf 57535885 57535885) (.lf 61849295 63919371))) (.lf 84288709 84288709)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_78_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57556548 57556548) (.lf 61909739 63943739)) (.spT (.lf 57578122 57578122) (.lf 61909739 63973983))) (.lf 84431162 84431162)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_78_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57600578 57600578) (.lf 61970183 64003443)) (.spT (.lf 57623890 57623890) (.lf 62000471 64033731))) (.lf 84576457 84576457)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_78_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57648033 57648033) (.lf 62030715 64063234)) (.spT (.lf 57672981 57672981) (.lf 62061048 64093566))) (.lf 84724404 84724404)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_78_p8 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57698711 57698711) (.lf 62091225 64122446)) (.spT (.lf 57725199 57725199) (.lf 62151979 64183200))) (.lf 84874828 84874828)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_78_p9 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57752424 57752424) (.lf 62182223 64212700)) (.spT (.lf 57780363 57780363) (.lf 62243067 64243122))) (.lf 85027568 85027568)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_78_p10 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57808998 57808998) (.lf 62243067 64297915)) (.spT (.lf 57838307 57838307) (.lf 62304030 64328396))) (.lf 85182474 85182474)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_78_p11 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57868272 57868272) (.lf 62344254 64367476)) (.spT (.lf 57898874 57898874) (.lf 62374725 64397947))) (.lf 85339409 85339409)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_78_p12 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57930095 57930095) (.lf 62435252 64427240)) (.spT (.lf 57961919 57961919) (.lf 62465768 64457756))) (.lf 85498245 85498245)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_78_p13 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57994329 57994329) (.lf 62505680 64512516)) (.spT (.lf 58027309 58027309) (.lf 62566691 64543022))) (.lf 85658863 85658863)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_78_p14 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58060842 58060842) (.lf 62597256 64603418)) (.spT (.lf 58094916 58094916) (.lf 62627806 64633968))) (.lf 85821154 85821154)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_78_p15 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58129514 58129514) (.lf 62689026 64663677)) (.spT (.lf 58164624 58164624) (.lf 62750246 64724896))) (.lf 85985017 85985017)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_78 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57396101 57396101) (.lf 61578099 63686111)) (.spT (.lf 57407109 57407109) (.lf 61638175 63746187))) (.lf 83751716 83751716)) (.spT (.spC (.spT (.lf 57419335 57419335) (.lf 61638307 63740518)) (.spT (.lf 57432741 57432741) (.lf 61668389 63740518))) (.lf 83880551 83880551))) (.spC (.spT (.spC (.spT (.lf 57447288 57447288) (.lf 61698530 63800211)) (.spT (.lf 57462938 57462938) (.lf 61728642 63830323))) (.lf 84013169 84013169)) (.spT (.spC (.spT (.lf 57479656 57479656) (.lf 61758797 63829630)) (.spT (.lf 57497409 57497409) (.lf 61788953 63859785))) (.lf 84149303 84149303)))) (.spC (.spC (.spT (.spC (.spT (.lf 57516162 57516162) (.lf 61819095 63889172)) (.spT (.lf 57535885 57535885) (.lf 61849295 63919371))) (.lf 84288709 84288709)) (.spT (.spC (.spT (.lf 57556548 57556548) (.lf 61909739 63943739)) (.spT (.lf 57578122 57578122) (.lf 61909739 63973983))) (.lf 84431162 84431162))) (.spC (.spT (.spC (.spT (.lf 57600578 57600578) (.lf 61970183 64003443)) (.spT (.lf 57623890 57623890) (.lf 62000471 64033731))) (.lf 84576457 84576457)) (.spT (.spC (.spT (.lf 57648033 57648033) (.lf 62030715 64063234)) (.spT (.lf 57672981 57672981) (.lf 62061048 64093566))) (.lf 84724404 84724404))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57698711 57698711) (.lf 62091225 64122446)) (.spT (.lf 57725199 57725199) (.lf 62151979 64183200))) (.lf 84874828 84874828)) (.spT (.spC (.spT (.lf 57752424 57752424) (.lf 62182223 64212700)) (.spT (.lf 57780363 57780363) (.lf 62243067 64243122))) (.lf 85027568 85027568))) (.spC (.spT (.spC (.spT (.lf 57808998 57808998) (.lf 62243067 64297915)) (.spT (.lf 57838307 57838307) (.lf 62304030 64328396))) (.lf 85182474 85182474)) (.spT (.spC (.spT (.lf 57868272 57868272) (.lf 62344254 64367476)) (.spT (.lf 57898874 57898874) (.lf 62374725 64397947))) (.lf 85339409 85339409)))) (.spC (.spC (.spT (.spC (.spT (.lf 57930095 57930095) (.lf 62435252 64427240)) (.spT (.lf 57961919 57961919) (.lf 62465768 64457756))) (.lf 85498245 85498245)) (.spT (.spC (.spT (.lf 57994329 57994329) (.lf 62505680 64512516)) (.spT (.lf 58027309 58027309) (.lf 62566691 64543022))) (.lf 85658863 85658863))) (.spC (.spT (.spC (.spT (.lf 58060842 58060842) (.lf 62597256 64603418)) (.spT (.lf 58094916 58094916) (.lf 62627806 64633968))) (.lf 85821154 85821154)) (.spT (.spC (.spT (.lf 58129514 58129514) (.lf 62689026 64663677)) (.spT (.lf 58164624 58164624) (.lf 62750246 64724896))) (.lf 85985017 85985017)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) c4_B0c_sub_78_p0 c4_B0c_sub_78_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) c4_B0c_sub_78_p2 c4_B0c_sub_78_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) c4_B0c_sub_78_p4 c4_B0c_sub_78_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) c4_B0c_sub_78_p6 c4_B0c_sub_78_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) c4_B0c_sub_78_p8 c4_B0c_sub_78_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) c4_B0c_sub_78_p10 c4_B0c_sub_78_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) c4_B0c_sub_78_p12 c4_B0c_sub_78_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) c4_B0c_sub_78_p14 c4_B0c_sub_78_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 61710006 64144478) (.spT (.lf 57999824 57999824) (.lf 61740138 64084214))) (.lf 82563429 82563429)) (.spT (.spC (.spT (.lf 57937263 57937263) (.lf 61710006 64035567)) (.spT (.lf 57878895 57878895) (.lf 61649772 63975332))) (.lf 82562278 82562278))) (.spC (.spT (.spC (.spT (.lf 57824526 57824526) (.lf 61630760 63951753)) (.spT (.lf 57773974 57773974) (.lf 61570691 63891684))) (.lf 82575841 82575841)) (.spT (.spC (.spT (.lf 57727066 57727066) (.lf 61570691 63856893)) (.spT (.lf 57683641 57683641) (.lf 61540657 63826859))) (.lf 82602735 82602735)))) (.spC (.spC (.spT (.spC (.spT (.lf 57643545 57643545) (.lf 61510608 63796827)) (.spT (.lf 57606634 57606634) (.lf 61480573 63736758))) (.lf 82641733 82641733)) (.spT (.spC (.spT (.lf 57572771 57572771) (.lf 61480573 63736758)) (.spT (.lf 57541828 57541828) (.lf 61450539 63706723))) (.lf 82691748 82691748))) (.spC (.spT (.spC (.spT (.lf 57513682 57513682) (.lf 61420460 63671629)) (.spT (.lf 57488218 57488218) (.lf 61420460 63671629))) (.lf 82751811 82751811)) (.spT (.spC (.spT (.lf 57465326 57465326) (.lf 61450451 63666569)) (.spT (.lf 57444903 57444903) (.lf 61390323 63606441))) (.lf 82821056 82821056))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57426848 57426848) (.lf 61411539 63616749)) (.spT (.lf 57411070 57411070) (.lf 61411539 63616749))) (.lf 82898707 82898707)) (.spT (.spC (.spT (.lf 57397479 57397479) (.lf 61411568 63616531)) (.spT (.lf 57385991 57385991) (.lf 61411568 63616531))) (.lf 82984067 82984067))) (.spC (.spT (.spC (.spT (.lf 57376525 57376525) (.lf 61411597 63591546)) (.spT (.lf 57369004 57369004) (.lf 61411597 63591546))) (.lf 83076511 83076511)) (.spT (.spC (.spT (.lf 57363357 57363357) (.lf 61441583 63616151)) (.spT (.lf 57359513 57359513) (.lf 61441583 63616151))) (.lf 83175472 83175472)))) (.spC (.spC (.spT (.spC (.spT (.lf 57357407 57357407) (.lf 61471570 63615600)) (.spT (.lf 57356975 57356975) (.lf 61471570 63615600))) (.lf 83280440 83280440)) (.spT (.spC (.spT (.lf 57358157 57358157) (.lf 61481803 63615161)) (.spT (.lf 57360895 57360895) (.lf 61481803 63645167))) (.lf 83390949 83390949))) (.spC (.spT (.spC (.spT (.lf 57365136 57365136) (.lf 61511838 63639721)) (.spT (.lf 57370826 57370826) (.lf 61541873 63669756))) (.lf 83506581 83506581)) (.spT (.spC (.spT (.lf 57377915 57377915) (.lf 61571937 63679353)) (.spT (.lf 57386355 57386355) (.lf 61571937 63679353))) (.lf 83626953 83626953)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57396101 57396101) (.lf 61578099 63686111)) (.spT (.lf 57407109 57407109) (.lf 61638175 63746187))) (.lf 83751716 83751716)) (.spT (.spC (.spT (.lf 57419335 57419335) (.lf 61638307 63740518)) (.spT (.lf 57432741 57432741) (.lf 61668389 63740518))) (.lf 83880551 83880551))) (.spC (.spT (.spC (.spT (.lf 57447288 57447288) (.lf 61698530 63800211)) (.spT (.lf 57462938 57462938) (.lf 61728642 63830323))) (.lf 84013169 84013169)) (.spT (.spC (.spT (.lf 57479656 57479656) (.lf 61758797 63829630)) (.spT (.lf 57497409 57497409) (.lf 61788953 63859785))) (.lf 84149303 84149303)))) (.spC (.spC (.spT (.spC (.spT (.lf 57516162 57516162) (.lf 61819095 63889172)) (.spT (.lf 57535885 57535885) (.lf 61849295 63919371))) (.lf 84288709 84288709)) (.spT (.spC (.spT (.lf 57556548 57556548) (.lf 61909739 63943739)) (.spT (.lf 57578122 57578122) (.lf 61909739 63973983))) (.lf 84431162 84431162))) (.spC (.spT (.spC (.spT (.lf 57600578 57600578) (.lf 61970183 64003443)) (.spT (.lf 57623890 57623890) (.lf 62000471 64033731))) (.lf 84576457 84576457)) (.spT (.spC (.spT (.lf 57648033 57648033) (.lf 62030715 64063234)) (.spT (.lf 57672981 57672981) (.lf 62061048 64093566))) (.lf 84724404 84724404))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57698711 57698711) (.lf 62091225 64122446)) (.spT (.lf 57725199 57725199) (.lf 62151979 64183200))) (.lf 84874828 84874828)) (.spT (.spC (.spT (.lf 57752424 57752424) (.lf 62182223 64212700)) (.spT (.lf 57780363 57780363) (.lf 62243067 64243122))) (.lf 85027568 85027568))) (.spC (.spT (.spC (.spT (.lf 57808998 57808998) (.lf 62243067 64297915)) (.spT (.lf 57838307 57838307) (.lf 62304030 64328396))) (.lf 85182474 85182474)) (.spT (.spC (.spT (.lf 57868272 57868272) (.lf 62344254 64367476)) (.spT (.lf 57898874 57898874) (.lf 62374725 64397947))) (.lf 85339409 85339409)))) (.spC (.spC (.spT (.spC (.spT (.lf 57930095 57930095) (.lf 62435252 64427240)) (.spT (.lf 57961919 57961919) (.lf 62465768 64457756))) (.lf 85498245 85498245)) (.spT (.spC (.spT (.lf 57994329 57994329) (.lf 62505680 64512516)) (.spT (.lf 58027309 58027309) (.lf 62566691 64543022))) (.lf 85658863 85658863))) (.spC (.spT (.spC (.spT (.lf 58060842 58060842) (.lf 62597256 64603418)) (.spT (.lf 58094916 58094916) (.lf 62627806 64633968))) (.lf 85821154 85821154)) (.spT (.spC (.spT (.lf 58129514 58129514) (.lf 62689026 64663677)) (.spT (.lf 58164624 58164624) (.lf 62750246 64724896))) (.lf 85985017 85985017)))))) = true) :=
  ⟨c4_B0c_sub_77, c4_B0c_sub_78⟩
