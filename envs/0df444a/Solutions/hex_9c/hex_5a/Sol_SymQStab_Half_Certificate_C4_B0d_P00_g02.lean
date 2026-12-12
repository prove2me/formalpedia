-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P00_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:25:31.921929+00:00
-- url     : https://prove2.me/submissions/7c8a7dfe-1e88-4383-95e7-becfe4a706e7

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_9_p0 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30152188 30152188) (.lf 33136449 35446236)) (.spT (.lf 30069881 30069881) (.lf 33071792 35365415))) (.spC (.spT (.lf 29989591 29989591) (.lf 32991161 35268620)) (.spT (.lf 29911252 29911252) (.lf 32942857 35204215)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_9_p1 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29834803 29834803) (.lf 32862648 35124100)) (.spT (.lf 29760183 29760183) (.lf 32782534 35043986))) (.spC (.spT (.lf 29687335 29687335) (.lf 32718568 34964029)) (.spT (.lf 29616204 29616204) (.lf 32654727 34884227)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_9_p2 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29546738 29546738) (.lf 32591002 34820408)) (.spT (.lf 29478886 29478886) (.lf 32527410 34756816))) (.spC (.spT (.lf 29412598 29412598) (.lf 32463941 34693286)) (.spT (.lf 29347829 29347829) (.lf 32416433 34614105)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_9_p3 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29284534 29284534) (.lf 32353304 34551100)) (.spT (.lf 29222668 29222668) (.lf 32305958 34487971))) (.spC (.spT (.lf 29162192 29162192) (.lf 32242883 34440617)) (.spT (.lf 29103064 29103064) (.lf 32195699 34361976)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_9_p4 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29045247 29045247) (.lf 32134505 34300807)) (.spT (.lf 28988703 28988703) (.lf 32087456 34253758))) (.spC (.spT (.lf 28933397 28933397) (.lf 32040545 34191179)) (.spT (.lf 28879294 28879294) (.lf 31993633 34144267)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_9_p5 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28826361 28826361) (.lf 31946782 34081871)) (.spT (.lf 28774566 28774566) (.lf 31900031 34035119))) (.spC (.spT (.lf 28723879 28723879) (.lf 31837810 33972868)) (.spT (.lf 28674270 28674270) (.lf 31806718 33926230)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_9_p6 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28625709 28625709) (.lf 31760336 33879893)) (.spT (.lf 28578170 28578170) (.lf 31713834 33833392))) (.spC (.spT (.lf 28531625 28531625) (.lf 31682834 33786890)) (.spT (.lf 28486049 28486049) (.lf 31636468 33740525)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_9_p7 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28441417 28441417) (.lf 31605603 33694265)) (.spT (.lf 28397705 28397705) (.lf 31559351 33648013))) (.spC (.spT (.lf 28354889 28354889) (.lf 31528554 33601836)) (.spT (.lf 28312947 28312947) (.lf 31482415 33555697)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_9 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 30152188 30152188) (.lf 33136449 35446236)) (.spT (.lf 30069881 30069881) (.lf 33071792 35365415))) (.spC (.spT (.lf 29989591 29989591) (.lf 32991161 35268620)) (.spT (.lf 29911252 29911252) (.lf 32942857 35204215)))) (.spC (.spC (.spT (.lf 29834803 29834803) (.lf 32862648 35124100)) (.spT (.lf 29760183 29760183) (.lf 32782534 35043986))) (.spC (.spT (.lf 29687335 29687335) (.lf 32718568 34964029)) (.spT (.lf 29616204 29616204) (.lf 32654727 34884227))))) (.spC (.spC (.spC (.spT (.lf 29546738 29546738) (.lf 32591002 34820408)) (.spT (.lf 29478886 29478886) (.lf 32527410 34756816))) (.spC (.spT (.lf 29412598 29412598) (.lf 32463941 34693286)) (.spT (.lf 29347829 29347829) (.lf 32416433 34614105)))) (.spC (.spC (.spT (.lf 29284534 29284534) (.lf 32353304 34551100)) (.spT (.lf 29222668 29222668) (.lf 32305958 34487971))) (.spC (.spT (.lf 29162192 29162192) (.lf 32242883 34440617)) (.spT (.lf 29103064 29103064) (.lf 32195699 34361976)))))) (.spC (.spC (.spC (.spC (.spT (.lf 29045247 29045247) (.lf 32134505 34300807)) (.spT (.lf 28988703 28988703) (.lf 32087456 34253758))) (.spC (.spT (.lf 28933397 28933397) (.lf 32040545 34191179)) (.spT (.lf 28879294 28879294) (.lf 31993633 34144267)))) (.spC (.spC (.spT (.lf 28826361 28826361) (.lf 31946782 34081871)) (.spT (.lf 28774566 28774566) (.lf 31900031 34035119))) (.spC (.spT (.lf 28723879 28723879) (.lf 31837810 33972868)) (.spT (.lf 28674270 28674270) (.lf 31806718 33926230))))) (.spC (.spC (.spC (.spT (.lf 28625709 28625709) (.lf 31760336 33879893)) (.spT (.lf 28578170 28578170) (.lf 31713834 33833392))) (.spC (.spT (.lf 28531625 28531625) (.lf 31682834 33786890)) (.spT (.lf 28486049 28486049) (.lf 31636468 33740525)))) (.spC (.spC (.spT (.lf 28441417 28441417) (.lf 31605603 33694265)) (.spT (.lf 28397705 28397705) (.lf 31559351 33648013))) (.spC (.spT (.lf 28354889 28354889) (.lf 31528554 33601836)) (.spT (.lf 28312947 28312947) (.lf 31482415 33555697))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) c4_B0d_sub_9_p0 c4_B0d_sub_9_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) c4_B0d_sub_9_p2 c4_B0d_sub_9_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) c4_B0d_sub_9_p4 c4_B0d_sub_9_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) c4_B0d_sub_9_p6 c4_B0d_sub_9_p7)))

private theorem c4_B0d_sub_10_p0 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 52758394 56887806) (.lf 52758394 56887806)) (.lf 60565690 65523149)) (.spT (.lf 54409183 54409183) (.lf 60182363 65080848))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_10_p1 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.lf 54037214 54037214) (.lf 59830670 64670869)) (.spT (.lf 53691662 53691662) (.lf 59539381 64321322))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_10_p2 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53370134 53370134) (.lf 59221825 64003844)) (.spT (.lf 53070517 53070517) (.lf 58933220 63657517))) (.spC (.spT (.lf 52790933 52790933) (.lf 58675744 63371265)) (.spT (.lf 52529710 52529710) (.lf 58475486 63085182)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_10_p3 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52285355 52285355) (.lf 58253115 62865004)) (.spT (.lf 52056529 52056529) (.lf 58026007 62581119))) (.spC (.spT (.lf 51842029 51842029) (.lf 57827869 62354675)) (.spT (.lf 51640772 51640772) (.lf 57658699 62157310)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_10_p4 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51451776 51451776) (.lf 57490564 61960539)) (.spT (.lf 51274156 51274156) (.lf 57322381 61764326))) (.spC (.spT (.lf 51107106 51107106) (.lf 57182774 61624610)) (.spT (.lf 50949894 50949894) (.lf 57043304 61429352)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_10_p5 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50801850 50801850) (.lf 56918466 61279149)) (.spT (.lf 50662366 50662366) (.lf 56807405 61168089))) (.spC (.spT (.lf 50530882 50530882) (.lf 56696561 61029426)) (.spT (.lf 50406886 50406886) (.lf 56585934 60891141)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_10_p6 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50289908 50289908) (.lf 56475790 60753395)) (.spT (.lf 50179515 50179515) (.lf 56393143 60643198))) (.spC (.spT (.lf 50075306 50075306) (.lf 56310562 60533122)) (.spT (.lf 49976915 49976915) (.lf 56228117 60450677)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_10_p7 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 49884001 49884001) (.lf 56146577 60341721)) (.spT (.lf 49796247 49796247) (.lf 56091773 60259515))) (.spC (.spT (.lf 49713363 49713363) (.lf 56009701 60177483)) (.spT (.lf 49635075 49635075) (.lf 55955030 60095478)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_10_p8 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 49561133 49561133) (.lf 55900200 60040594)) (.spT (.lf 49491301 49491301) (.lf 55845636 59958749))) (.spC (.spT (.lf 49425360 49425360) (.lf 55791153 59904252)) (.spT (.lf 49363107 49363107) (.lf 55763911 59849768)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_10 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 52758394 56887806) (.lf 52758394 56887806)) (.lf 60565690 65523149)) (.spT (.lf 54409183 54409183) (.lf 60182363 65080848))) (.spC (.spT (.lf 54037214 54037214) (.lf 59830670 64670869)) (.spT (.lf 53691662 53691662) (.lf 59539381 64321322)))) (.spC (.spC (.spT (.lf 53370134 53370134) (.lf 59221825 64003844)) (.spT (.lf 53070517 53070517) (.lf 58933220 63657517))) (.spC (.spT (.lf 52790933 52790933) (.lf 58675744 63371265)) (.spT (.lf 52529710 52529710) (.lf 58475486 63085182))))) (.spC (.spC (.spC (.spT (.lf 52285355 52285355) (.lf 58253115 62865004)) (.spT (.lf 52056529 52056529) (.lf 58026007 62581119))) (.spC (.spT (.lf 51842029 51842029) (.lf 57827869 62354675)) (.spT (.lf 51640772 51640772) (.lf 57658699 62157310)))) (.spC (.spC (.spT (.lf 51451776 51451776) (.lf 57490564 61960539)) (.spT (.lf 51274156 51274156) (.lf 57322381 61764326))) (.spC (.spT (.lf 51107106 51107106) (.lf 57182774 61624610)) (.spT (.lf 50949894 50949894) (.lf 57043304 61429352)))))) (.spC (.spC (.spC (.spC (.spT (.lf 50801850 50801850) (.lf 56918466 61279149)) (.spT (.lf 50662366 50662366) (.lf 56807405 61168089))) (.spC (.spT (.lf 50530882 50530882) (.lf 56696561 61029426)) (.spT (.lf 50406886 50406886) (.lf 56585934 60891141)))) (.spC (.spC (.spT (.lf 50289908 50289908) (.lf 56475790 60753395)) (.spT (.lf 50179515 50179515) (.lf 56393143 60643198))) (.spC (.spT (.lf 50075306 50075306) (.lf 56310562 60533122)) (.spT (.lf 49976915 49976915) (.lf 56228117 60450677))))) (.spC (.spC (.spC (.spT (.lf 49884001 49884001) (.lf 56146577 60341721)) (.spT (.lf 49796247 49796247) (.lf 56091773 60259515))) (.spC (.spT (.lf 49713363 49713363) (.lf 56009701 60177483)) (.spT (.lf 49635075 49635075) (.lf 55955030 60095478)))) (.spC (.spC (.spT (.lf 49561133 49561133) (.lf 55900200 60040594)) (.spT (.lf 49491301 49491301) (.lf 55845636 59958749))) (.spC (.spT (.lf 49425360 49425360) (.lf 55791153 59904252)) (.spT (.lf 49363107 49363107) (.lf 55763911 59849768))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) c4_B0d_sub_10_p0 c4_B0d_sub_10_p1) c4_B0d_sub_10_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) c4_B0d_sub_10_p3 c4_B0d_sub_10_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) c4_B0d_sub_10_p5 c4_B0d_sub_10_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) c4_B0d_sub_10_p7 c4_B0d_sub_10_p8)))

private theorem c4_B0d_sub_11_p0 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 91341524 99739269) (.lf 91341524 99739269)) (.spC (.lf 122205784 134774374) (.lf 122205784 134774374))) (.spT (.lf 94790314 94790314) (.lf 106150462 116425898))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_11_p1 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.lf 94192572 94192572) (.lf 105633559 115805131)) (.spT (.lf 93688875 93688875) (.lf 105221331 115186788))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_11_p2 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 93263738 93263738) (.lf 104918538 114783136)) (.spT (.lf 92904803 92904803) (.lf 104611759 114374096))) (.spC (.spT (.lf 92602094 92602094) (.lf 104407638 114068114)) (.spT (.lf 92347474 92347474) (.lf 104203916 113762531)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_11_p3 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 92134247 92134247) (.lf 104055029 113564442)) (.spT (.lf 91956854 91956854) (.lf 103953463 113361309))) (.spC (.spT (.lf 91810644 91810644) (.lf 103852045 113209182)) (.spT (.lf 91691699 91691699) (.lf 103801336 113107764)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_11_p4 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 91596699 91596699) (.lf 103801385 113057154)) (.spT (.lf 91522809 91522809) (.lf 103750726 112955835))) (.spC (.spT (.lf 91467602 91467602) (.lf 103750701 112905175)) (.spT (.lf 91428982 91428982) (.lf 103801385 112905175)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_11 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 91341524 99739269) (.lf 91341524 99739269)) (.spC (.lf 122205784 134774374) (.lf 122205784 134774374))) (.spT (.lf 94790314 94790314) (.lf 106150462 116425898))) (.spC (.spT (.lf 94192572 94192572) (.lf 105633559 115805131)) (.spT (.lf 93688875 93688875) (.lf 105221331 115186788)))) (.spC (.spC (.spT (.lf 93263738 93263738) (.lf 104918538 114783136)) (.spT (.lf 92904803 92904803) (.lf 104611759 114374096))) (.spC (.spT (.lf 92602094 92602094) (.lf 104407638 114068114)) (.spT (.lf 92347474 92347474) (.lf 104203916 113762531))))) (.spC (.spC (.spC (.spT (.lf 92134247 92134247) (.lf 104055029 113564442)) (.spT (.lf 91956854 91956854) (.lf 103953463 113361309))) (.spC (.spT (.lf 91810644 91810644) (.lf 103852045 113209182)) (.spT (.lf 91691699 91691699) (.lf 103801336 113107764)))) (.spC (.spC (.spT (.lf 91596699 91596699) (.lf 103801385 113057154)) (.spT (.lf 91522809 91522809) (.lf 103750726 112955835))) (.spC (.spT (.lf 91467602 91467602) (.lf 103750701 112905175)) (.spT (.lf 91428982 91428982) (.lf 103801385 112905175)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) c4_B0d_sub_11_p0 c4_B0d_sub_11_p1) c4_B0d_sub_11_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) c4_B0d_sub_11_p3 c4_B0d_sub_11_p4))

private theorem c4_B0d_sub_12_p0 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 167605372 187614196) (.lf 167605372 187614196)) (.spC (.lf 227850621 259445070) (.lf 227850621 259445070))) (.spT (.lf 175933399 175933399) (.lf 196957878 221795738))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_12_p1 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 175334885 175334885) (.lf 196573944 221124042)) (.spT (.lf 175028948 175028948) (.lf 196573944 220740108))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_12_p2 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 174932829 174932829) (.lf 196764880 220643750)) (.spT (.lf 174990628 174990628) (.lf 197053251 220643750))) (.spC (.spT (.lf 175163399 175163399) (.lf 197438497 220835997)) (.spT (.lf 175423298 175423298) (.lf 197920996 221221996)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_12 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 167605372 187614196) (.lf 167605372 187614196)) (.spC (.lf 227850621 259445070) (.lf 227850621 259445070))) (.spT (.lf 175933399 175933399) (.lf 196957878 221795738))) (.spC (.spT (.lf 175334885 175334885) (.lf 196573944 221124042)) (.spT (.lf 175028948 175028948) (.lf 196573944 220740108)))) (.spC (.spC (.spT (.lf 174932829 174932829) (.lf 196764880 220643750)) (.spT (.lf 174990628 174990628) (.lf 197053251 220643750))) (.spC (.spT (.lf 175163399 175163399) (.lf 197438497 220835997)) (.spT (.lf 175423298 175423298) (.lf 197920996 221221996))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) c4_B0d_sub_12_p0 c4_B0d_sub_12_p1) c4_B0d_sub_12_p2)

private theorem c4_B0d_sub_13_p0 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 315604983 369441903) (.lf 315604983 369441903)) (.spC (.lf 430039122 522506675) (.lf 430039122 522506675))) (.spT (.spC (.lf 315645595 368344664) (.lf 315645595 368344664)) (.lf 374098483 444333418))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_13_p1 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 317338477 368661346) (.lf 317338477 368661346)) (.lf 376104862 445057646)) (.spT (.spC (.lf 319516290 369980709) (.lf 319516290 369980709)) (.lf 378685974 446901297))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_13 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 315604983 369441903) (.lf 315604983 369441903)) (.spC (.lf 430039122 522506675) (.lf 430039122 522506675))) (.spT (.spC (.lf 315645595 368344664) (.lf 315645595 368344664)) (.lf 374098483 444333418))) (.spC (.spT (.spC (.lf 317338477 368661346) (.lf 317338477 368661346)) (.lf 376104862 445057646)) (.spT (.spC (.lf 319516290 369980709) (.lf 319516290 369980709)) (.lf 378685974 446901297)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B0d_sub_13_p0 c4_B0d_sub_13_p1)

theorem c4_B0d_sub_14 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 599698314 766096988) (.lf 599698314 766096988)) (.lf 704232882 936653389)) (.spT (.spC (.lf 606338907 769645851) (.lf 606338907 769645851)) (.lf 715312259 942885538))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_15 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1110815059 1711155474) (.lf 1110815059 1711155474)) (.lf 1304443372 2149366919)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_bot_s0_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 30152188 30152188) (.lf 33136449 35446236)) (.spT (.lf 30069881 30069881) (.lf 33071792 35365415))) (.spC (.spT (.lf 29989591 29989591) (.lf 32991161 35268620)) (.spT (.lf 29911252 29911252) (.lf 32942857 35204215)))) (.spC (.spC (.spT (.lf 29834803 29834803) (.lf 32862648 35124100)) (.spT (.lf 29760183 29760183) (.lf 32782534 35043986))) (.spC (.spT (.lf 29687335 29687335) (.lf 32718568 34964029)) (.spT (.lf 29616204 29616204) (.lf 32654727 34884227))))) (.spC (.spC (.spC (.spT (.lf 29546738 29546738) (.lf 32591002 34820408)) (.spT (.lf 29478886 29478886) (.lf 32527410 34756816))) (.spC (.spT (.lf 29412598 29412598) (.lf 32463941 34693286)) (.spT (.lf 29347829 29347829) (.lf 32416433 34614105)))) (.spC (.spC (.spT (.lf 29284534 29284534) (.lf 32353304 34551100)) (.spT (.lf 29222668 29222668) (.lf 32305958 34487971))) (.spC (.spT (.lf 29162192 29162192) (.lf 32242883 34440617)) (.spT (.lf 29103064 29103064) (.lf 32195699 34361976)))))) (.spC (.spC (.spC (.spC (.spT (.lf 29045247 29045247) (.lf 32134505 34300807)) (.spT (.lf 28988703 28988703) (.lf 32087456 34253758))) (.spC (.spT (.lf 28933397 28933397) (.lf 32040545 34191179)) (.spT (.lf 28879294 28879294) (.lf 31993633 34144267)))) (.spC (.spC (.spT (.lf 28826361 28826361) (.lf 31946782 34081871)) (.spT (.lf 28774566 28774566) (.lf 31900031 34035119))) (.spC (.spT (.lf 28723879 28723879) (.lf 31837810 33972868)) (.spT (.lf 28674270 28674270) (.lf 31806718 33926230))))) (.spC (.spC (.spC (.spT (.lf 28625709 28625709) (.lf 31760336 33879893)) (.spT (.lf 28578170 28578170) (.lf 31713834 33833392))) (.spC (.spT (.lf 28531625 28531625) (.lf 31682834 33786890)) (.spT (.lf 28486049 28486049) (.lf 31636468 33740525)))) (.spC (.spC (.spT (.lf 28441417 28441417) (.lf 31605603 33694265)) (.spT (.lf 28397705 28397705) (.lf 31559351 33648013))) (.spC (.spT (.lf 28354889 28354889) (.lf 31528554 33601836)) (.spT (.lf 28312947 28312947) (.lf 31482415 33555697))))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 52758394 56887806) (.lf 52758394 56887806)) (.lf 60565690 65523149)) (.spT (.lf 54409183 54409183) (.lf 60182363 65080848))) (.spC (.spT (.lf 54037214 54037214) (.lf 59830670 64670869)) (.spT (.lf 53691662 53691662) (.lf 59539381 64321322)))) (.spC (.spC (.spT (.lf 53370134 53370134) (.lf 59221825 64003844)) (.spT (.lf 53070517 53070517) (.lf 58933220 63657517))) (.spC (.spT (.lf 52790933 52790933) (.lf 58675744 63371265)) (.spT (.lf 52529710 52529710) (.lf 58475486 63085182))))) (.spC (.spC (.spC (.spT (.lf 52285355 52285355) (.lf 58253115 62865004)) (.spT (.lf 52056529 52056529) (.lf 58026007 62581119))) (.spC (.spT (.lf 51842029 51842029) (.lf 57827869 62354675)) (.spT (.lf 51640772 51640772) (.lf 57658699 62157310)))) (.spC (.spC (.spT (.lf 51451776 51451776) (.lf 57490564 61960539)) (.spT (.lf 51274156 51274156) (.lf 57322381 61764326))) (.spC (.spT (.lf 51107106 51107106) (.lf 57182774 61624610)) (.spT (.lf 50949894 50949894) (.lf 57043304 61429352)))))) (.spC (.spC (.spC (.spC (.spT (.lf 50801850 50801850) (.lf 56918466 61279149)) (.spT (.lf 50662366 50662366) (.lf 56807405 61168089))) (.spC (.spT (.lf 50530882 50530882) (.lf 56696561 61029426)) (.spT (.lf 50406886 50406886) (.lf 56585934 60891141)))) (.spC (.spC (.spT (.lf 50289908 50289908) (.lf 56475790 60753395)) (.spT (.lf 50179515 50179515) (.lf 56393143 60643198))) (.spC (.spT (.lf 50075306 50075306) (.lf 56310562 60533122)) (.spT (.lf 49976915 49976915) (.lf 56228117 60450677))))) (.spC (.spC (.spC (.spT (.lf 49884001 49884001) (.lf 56146577 60341721)) (.spT (.lf 49796247 49796247) (.lf 56091773 60259515))) (.spC (.spT (.lf 49713363 49713363) (.lf 56009701 60177483)) (.spT (.lf 49635075 49635075) (.lf 55955030 60095478)))) (.spC (.spC (.spT (.lf 49561133 49561133) (.lf 55900200 60040594)) (.spT (.lf 49491301 49491301) (.lf 55845636 59958749))) (.spC (.spT (.lf 49425360 49425360) (.lf 55791153 59904252)) (.spT (.lf 49363107 49363107) (.lf 55763911 59849768))))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 91341524 99739269) (.lf 91341524 99739269)) (.spC (.lf 122205784 134774374) (.lf 122205784 134774374))) (.spT (.lf 94790314 94790314) (.lf 106150462 116425898))) (.spC (.spT (.lf 94192572 94192572) (.lf 105633559 115805131)) (.spT (.lf 93688875 93688875) (.lf 105221331 115186788)))) (.spC (.spC (.spT (.lf 93263738 93263738) (.lf 104918538 114783136)) (.spT (.lf 92904803 92904803) (.lf 104611759 114374096))) (.spC (.spT (.lf 92602094 92602094) (.lf 104407638 114068114)) (.spT (.lf 92347474 92347474) (.lf 104203916 113762531))))) (.spC (.spC (.spC (.spT (.lf 92134247 92134247) (.lf 104055029 113564442)) (.spT (.lf 91956854 91956854) (.lf 103953463 113361309))) (.spC (.spT (.lf 91810644 91810644) (.lf 103852045 113209182)) (.spT (.lf 91691699 91691699) (.lf 103801336 113107764)))) (.spC (.spC (.spT (.lf 91596699 91596699) (.lf 103801385 113057154)) (.spT (.lf 91522809 91522809) (.lf 103750726 112955835))) (.spC (.spT (.lf 91467602 91467602) (.lf 103750701 112905175)) (.spT (.lf 91428982 91428982) (.lf 103801385 112905175)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 167605372 187614196) (.lf 167605372 187614196)) (.spC (.lf 227850621 259445070) (.lf 227850621 259445070))) (.spT (.lf 175933399 175933399) (.lf 196957878 221795738))) (.spC (.spT (.lf 175334885 175334885) (.lf 196573944 221124042)) (.spT (.lf 175028948 175028948) (.lf 196573944 220740108)))) (.spC (.spC (.spT (.lf 174932829 174932829) (.lf 196764880 220643750)) (.spT (.lf 174990628 174990628) (.lf 197053251 220643750))) (.spC (.spT (.lf 175163399 175163399) (.lf 197438497 220835997)) (.spT (.lf 175423298 175423298) (.lf 197920996 221221996))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 315604983 369441903) (.lf 315604983 369441903)) (.spC (.lf 430039122 522506675) (.lf 430039122 522506675))) (.spT (.spC (.lf 315645595 368344664) (.lf 315645595 368344664)) (.lf 374098483 444333418))) (.spC (.spT (.spC (.lf 317338477 368661346) (.lf 317338477 368661346)) (.lf 376104862 445057646)) (.spT (.spC (.lf 319516290 369980709) (.lf 319516290 369980709)) (.lf 378685974 446901297)))) = true) ∧
    (evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 599698314 766096988) (.lf 599698314 766096988)) (.lf 704232882 936653389)) (.spT (.spC (.lf 606338907 769645851) (.lf 606338907 769645851)) (.lf 715312259 942885538))) = true) ∧
    (evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1110815059 1711155474) (.lf 1110815059 1711155474)) (.lf 1304443372 2149366919)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true) :=
  ⟨c4_B0d_sub_9, c4_B0d_sub_10, c4_B0d_sub_11, c4_B0d_sub_12, c4_B0d_sub_13, c4_B0d_sub_14, c4_B0d_sub_15, c4_B0d_bot_s0_2⟩
