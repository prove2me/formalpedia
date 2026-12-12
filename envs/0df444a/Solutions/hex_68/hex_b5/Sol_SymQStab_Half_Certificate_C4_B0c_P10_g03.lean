-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P10_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:18:17.067594+00:00
-- url     : https://prove2.me/submissions/0368204d-14b4-46d2-8ca2-6d6739b19845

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

private theorem c4_B0c_sub_173_p0 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232502588140518386229198192640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15497969 15497969) (.lf 16833174 17031640)) (.spT (.lf 15487561 15487561) (.lf 16816719 17015185))) (.lf 22706111 22706111)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_173_p1 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232502588140518386229198192640, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15477197 15477197) (.lf 16805417 17001593)) (.spT (.lf 15466876 15466876) (.lf 16805417 17001593))) (.lf 22675731 22675731)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_173_p2 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28476792 28476792) (.lf 31144413 31538411)) (.spT (.lf 28438691 28438691) (.lf 31113999 31507997))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_173_p3 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232657330645429058763560583168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15456597 15456597) (.lf 16788989 16983025)) (.spT (.lf 15446362 15446362) (.lf 16772658 16966694))) (.lf 22645603 22645603)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_173_p4 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232657330645429058763560583168, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15436169 15436169) (.lf 16767611 16964034)) (.spT (.lf 15426019 15426019) (.lf 16751221 16947643))) (.lf 22615726 22615726)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_173_p5 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28400906 28400906) (.lf 31053288 31452735)) (.spT (.lf 28363436 28363436) (.lf 31022933 31407203))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_173_p6 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232812073150339731297922973696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15415911 15415911) (.lf 16739835 16934230)) (.spT (.lf 15405845 15405845) (.lf 16731693 16926089))) (.lf 22586098 22586098)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_173_p7 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232812073150339731297922973696, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15395822 15395822) (.lf 16718519 16915295)) (.spT (.lf 15385840 15385840) (.lf 16710348 16907123))) (.lf 22556717 22556717)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_173_p8 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28326278 28326278) (.lf 30992637 31383939)) (.spT (.lf 28289430 28289430) (.lf 30932105 31323406))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_173_p9 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423232966815655250403832285364224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15375900 15375900) (.lf 16699006 16890391)) (.spT (.lf 15366001 15366001) (.lf 16690884 16882269))) (.lf 22527581 22527581)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_173_p10 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232966815655250403832285364224, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15356144 15356144) (.lf 16677742 16871502)) (.spT (.lf 15346329 15346329) (.lf 16669591 16863350))) (.lf 22498688 22498688)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_173_p11 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28252889 28252889) (.lf 30901949 31285818)) (.spT (.lf 28216653 28216653) (.lf 30871757 31240529))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_173 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15497969 15497969) (.lf 16833174 17031640)) (.spT (.lf 15487561 15487561) (.lf 16816719 17015185))) (.lf 22706111 22706111)) (.spT (.spC (.spT (.lf 15477197 15477197) (.lf 16805417 17001593)) (.spT (.lf 15466876 15466876) (.lf 16805417 17001593))) (.lf 22675731 22675731))) (.spC (.spT (.lf 28476792 28476792) (.lf 31144413 31538411)) (.spT (.lf 28438691 28438691) (.lf 31113999 31507997)))) (.spT (.spC (.spT (.spC (.spT (.lf 15456597 15456597) (.lf 16788989 16983025)) (.spT (.lf 15446362 15446362) (.lf 16772658 16966694))) (.lf 22645603 22645603)) (.spT (.spC (.spT (.lf 15436169 15436169) (.lf 16767611 16964034)) (.spT (.lf 15426019 15426019) (.lf 16751221 16947643))) (.lf 22615726 22615726))) (.spC (.spT (.lf 28400906 28400906) (.lf 31053288 31452735)) (.spT (.lf 28363436 28363436) (.lf 31022933 31407203))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15415911 15415911) (.lf 16739835 16934230)) (.spT (.lf 15405845 15405845) (.lf 16731693 16926089))) (.lf 22586098 22586098)) (.spT (.spC (.spT (.lf 15395822 15395822) (.lf 16718519 16915295)) (.spT (.lf 15385840 15385840) (.lf 16710348 16907123))) (.lf 22556717 22556717))) (.spC (.spT (.lf 28326278 28326278) (.lf 30992637 31383939)) (.spT (.lf 28289430 28289430) (.lf 30932105 31323406)))) (.spT (.spC (.spT (.spC (.spT (.lf 15375900 15375900) (.lf 16699006 16890391)) (.spT (.lf 15366001 15366001) (.lf 16690884 16882269))) (.lf 22527581 22527581)) (.spT (.spC (.spT (.lf 15356144 15356144) (.lf 16677742 16871502)) (.spT (.lf 15346329 15346329) (.lf 16669591 16863350))) (.lf 22498688 22498688))) (.spC (.spT (.lf 28252889 28252889) (.lf 30901949 31285818)) (.spT (.lf 28216653 28216653) (.lf 30871757 31240529)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232502588140518386229198192640, 0, true⟩) (by decide +kernel) c4_B0c_sub_173_p0 c4_B0c_sub_173_p1) c4_B0c_sub_173_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232657330645429058763560583168, 0, true⟩) (by decide +kernel) c4_B0c_sub_173_p3 c4_B0c_sub_173_p4) c4_B0c_sub_173_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232812073150339731297922973696, 0, true⟩) (by decide +kernel) c4_B0c_sub_173_p6 c4_B0c_sub_173_p7) c4_B0c_sub_173_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232966815655250403832285364224, 0, true⟩) (by decide +kernel) c4_B0c_sub_173_p9 c4_B0c_sub_173_p10) c4_B0c_sub_173_p11)))

private theorem c4_B0c_sub_174_p0 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233121558160161076366647754752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15336554 15336554) (.lf 16653402 16847394)) (.spT (.lf 15326820 15326820) (.lf 16653402 16839255))) (.lf 22470036 22470036)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_174_p1 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233121558160161076366647754752, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15317127 15317127) (.lf 16637171 16831189)) (.spT (.lf 15307475 15307475) (.lf 16620907 16814926))) (.lf 22441624 22441624)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_174_p2 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28180720 28180720) (.lf 30841834 31210440)) (.spT (.lf 28145087 28145087) (.lf 30781596 31150202))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_174_p3 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233276300665071748901010145280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15297863 15297863) (.lf 16617752 16800656)) (.spT (.lf 15288292 15288292) (.lf 16609670 16800656))) (.lf 22413451 22413451)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_174_p4 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233276300665071748901010145280, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15278761 15278761) (.lf 16596592 16781858)) (.spT (.lf 15269270 15269270) (.lf 16596592 16781858))) (.lf 22385513 22385513)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_174_p5 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28109753 28109753) (.lf 30751587 31122784)) (.spT (.lf 28074715 28074715) (.lf 30706519 31077716))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_174_p6 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233431043169982421435372535808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15259818 15259818) (.lf 16572324 16766787)) (.spT (.lf 15250407 15250407) (.lf 16572324 16750587))) (.lf 22357810 22357810)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_174_p7 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233431043169982421435372535808, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15241035 15241035) (.lf 16556172 16734477)) (.spT (.lf 15231703 15231703) (.lf 16556172 16734477))) (.lf 22330339 22330339)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_174_p8 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28039971 28039971) (.lf 30676693 31037092)) (.spT (.lf 28005519 28005519) (.lf 30646720 31007120))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_174_p9 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233585785674893093969734926336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15222410 15222410) (.lf 16528840 16716105)) (.spT (.lf 15213157 15213157) (.lf 16528840 16716105))) (.lf 22303100 22303100)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_174_p10 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233585785674893093969734926336, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15203942 15203942) (.lf 16515814 16700159)) (.spT (.lf 15194766 15194766) (.lf 16507746 16684022))) (.lf 22276090 22276090)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_174_p11 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27971357 27971357) (.lf 30593876 30967473)) (.spT (.lf 27937483 27937483) (.lf 30564058 30922745))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_174 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15336554 15336554) (.lf 16653402 16847394)) (.spT (.lf 15326820 15326820) (.lf 16653402 16839255))) (.lf 22470036 22470036)) (.spT (.spC (.spT (.lf 15317127 15317127) (.lf 16637171 16831189)) (.spT (.lf 15307475 15307475) (.lf 16620907 16814926))) (.lf 22441624 22441624))) (.spC (.spT (.lf 28180720 28180720) (.lf 30841834 31210440)) (.spT (.lf 28145087 28145087) (.lf 30781596 31150202)))) (.spT (.spC (.spT (.spC (.spT (.lf 15297863 15297863) (.lf 16617752 16800656)) (.spT (.lf 15288292 15288292) (.lf 16609670 16800656))) (.lf 22413451 22413451)) (.spT (.spC (.spT (.lf 15278761 15278761) (.lf 16596592 16781858)) (.spT (.lf 15269270 15269270) (.lf 16596592 16781858))) (.lf 22385513 22385513))) (.spC (.spT (.lf 28109753 28109753) (.lf 30751587 31122784)) (.spT (.lf 28074715 28074715) (.lf 30706519 31077716))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15259818 15259818) (.lf 16572324 16766787)) (.spT (.lf 15250407 15250407) (.lf 16572324 16750587))) (.lf 22357810 22357810)) (.spT (.spC (.spT (.lf 15241035 15241035) (.lf 16556172 16734477)) (.spT (.lf 15231703 15231703) (.lf 16556172 16734477))) (.lf 22330339 22330339))) (.spC (.spT (.lf 28039971 28039971) (.lf 30676693 31037092)) (.spT (.lf 28005519 28005519) (.lf 30646720 31007120)))) (.spT (.spC (.spT (.spC (.spT (.lf 15222410 15222410) (.lf 16528840 16716105)) (.spT (.lf 15213157 15213157) (.lf 16528840 16716105))) (.lf 22303100 22303100)) (.spT (.spC (.spT (.lf 15203942 15203942) (.lf 16515814 16700159)) (.spT (.lf 15194766 15194766) (.lf 16507746 16684022))) (.lf 22276090 22276090))) (.spC (.spT (.lf 27971357 27971357) (.lf 30593876 30967473)) (.spT (.lf 27937483 27937483) (.lf 30564058 30922745)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233121558160161076366647754752, 0, true⟩) (by decide +kernel) c4_B0c_sub_174_p0 c4_B0c_sub_174_p1) c4_B0c_sub_174_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233276300665071748901010145280, 0, true⟩) (by decide +kernel) c4_B0c_sub_174_p3 c4_B0c_sub_174_p4) c4_B0c_sub_174_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233431043169982421435372535808, 0, true⟩) (by decide +kernel) c4_B0c_sub_174_p6 c4_B0c_sub_174_p7) c4_B0c_sub_174_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233585785674893093969734926336, 0, true⟩) (by decide +kernel) c4_B0c_sub_174_p9 c4_B0c_sub_174_p10) c4_B0c_sub_174_p11)))

private theorem c4_B0c_sub_175_p0 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233740528179803766504097316864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15185629 15185629) (.lf 16499804 16684465)) (.spT (.lf 15176531 15176531) (.lf 16491744 16668344))) (.lf 22249308 22249308)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_175_p1 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233740528179803766504097316864, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15167472 15167472) (.lf 16480597 16652239)) (.spT (.lf 15158450 15158450) (.lf 16464565 16652239))) (.lf 22222752 22222752)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_175_p2 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27903894 27903894) (.lf 30527532 30886048)) (.spT (.lf 27870590 27870590) (.lf 30512619 30856221))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_175_p3 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233895270684714439038459707392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15149467 15149467) (.lf 16464487 16633063)) (.spT (.lf 15140522 15140522) (.lf 16448471 16633063))) (.lf 22196422 22196422)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_175_p4 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233895270684714439038459707392, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15131615 15131615) (.lf 16443522 16625301)) (.spT (.lf 15122746 15122746) (.lf 16427448 16609227))) (.lf 22170314 22170314)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_175_p5 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27837567 27837567) (.lf 30474792 30818358)) (.spT (.lf 27804824 27804824) (.lf 30430282 30773847))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_175_p6 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234050013189625111572822097920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15113915 15113915) (.lf 16424290 16593129)) (.spT (.lf 15105121 15105121) (.lf 16416302 16593129))) (.lf 22144427 22144427)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_175_p7 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234050013189625111572822097920, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15096365 15096365) (.lf 16403377 16585386)) (.spT (.lf 15087646 15087646) (.lf 16403377 16569351))) (.lf 22118761 22118761)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_175_p8 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27772358 27772358) (.lf 30393581 30743981)) (.spT (.lf 27740169 27740169) (.lf 30363885 30699437))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_175_p9 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234204755694535784107184488448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15078965 15078965) (.lf 16384251 16553351)) (.spT (.lf 15070320 15070320) (.lf 16384251 16553351))) (.lf 22093314 22093314)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_175_p10 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234204755694535784107184488448, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15061713 15061713) (.lf 16363388 16545627)) (.spT (.lf 15053142 15053142) (.lf 16363388 16529631))) (.lf 22068083 22068083)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_175_p11 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27708254 27708254) (.lf 30334298 30669705)) (.spT (.lf 27676611 27676611) (.lf 30289863 30625270))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_175 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15185629 15185629) (.lf 16499804 16684465)) (.spT (.lf 15176531 15176531) (.lf 16491744 16668344))) (.lf 22249308 22249308)) (.spT (.spC (.spT (.lf 15167472 15167472) (.lf 16480597 16652239)) (.spT (.lf 15158450 15158450) (.lf 16464565 16652239))) (.lf 22222752 22222752))) (.spC (.spT (.lf 27903894 27903894) (.lf 30527532 30886048)) (.spT (.lf 27870590 27870590) (.lf 30512619 30856221)))) (.spT (.spC (.spT (.spC (.spT (.lf 15149467 15149467) (.lf 16464487 16633063)) (.spT (.lf 15140522 15140522) (.lf 16448471 16633063))) (.lf 22196422 22196422)) (.spT (.spC (.spT (.lf 15131615 15131615) (.lf 16443522 16625301)) (.spT (.lf 15122746 15122746) (.lf 16427448 16609227))) (.lf 22170314 22170314))) (.spC (.spT (.lf 27837567 27837567) (.lf 30474792 30818358)) (.spT (.lf 27804824 27804824) (.lf 30430282 30773847))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15113915 15113915) (.lf 16424290 16593129)) (.spT (.lf 15105121 15105121) (.lf 16416302 16593129))) (.lf 22144427 22144427)) (.spT (.spC (.spT (.lf 15096365 15096365) (.lf 16403377 16585386)) (.spT (.lf 15087646 15087646) (.lf 16403377 16569351))) (.lf 22118761 22118761))) (.spC (.spT (.lf 27772358 27772358) (.lf 30393581 30743981)) (.spT (.lf 27740169 27740169) (.lf 30363885 30699437)))) (.spT (.spC (.spT (.spC (.spT (.lf 15078965 15078965) (.lf 16384251 16553351)) (.spT (.lf 15070320 15070320) (.lf 16384251 16553351))) (.lf 22093314 22093314)) (.spT (.spC (.spT (.lf 15061713 15061713) (.lf 16363388 16545627)) (.spT (.lf 15053142 15053142) (.lf 16363388 16529631))) (.lf 22068083 22068083))) (.spC (.spT (.lf 27708254 27708254) (.lf 30334298 30669705)) (.spT (.lf 27676611 27676611) (.lf 30289863 30625270)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233740528179803766504097316864, 0, true⟩) (by decide +kernel) c4_B0c_sub_175_p0 c4_B0c_sub_175_p1) c4_B0c_sub_175_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233895270684714439038459707392, 0, true⟩) (by decide +kernel) c4_B0c_sub_175_p3 c4_B0c_sub_175_p4) c4_B0c_sub_175_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234050013189625111572822097920, 0, true⟩) (by decide +kernel) c4_B0c_sub_175_p6 c4_B0c_sub_175_p7) c4_B0c_sub_175_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234204755694535784107184488448, 0, true⟩) (by decide +kernel) c4_B0c_sub_175_p9 c4_B0c_sub_175_p10) c4_B0c_sub_175_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15497969 15497969) (.lf 16833174 17031640)) (.spT (.lf 15487561 15487561) (.lf 16816719 17015185))) (.lf 22706111 22706111)) (.spT (.spC (.spT (.lf 15477197 15477197) (.lf 16805417 17001593)) (.spT (.lf 15466876 15466876) (.lf 16805417 17001593))) (.lf 22675731 22675731))) (.spC (.spT (.lf 28476792 28476792) (.lf 31144413 31538411)) (.spT (.lf 28438691 28438691) (.lf 31113999 31507997)))) (.spT (.spC (.spT (.spC (.spT (.lf 15456597 15456597) (.lf 16788989 16983025)) (.spT (.lf 15446362 15446362) (.lf 16772658 16966694))) (.lf 22645603 22645603)) (.spT (.spC (.spT (.lf 15436169 15436169) (.lf 16767611 16964034)) (.spT (.lf 15426019 15426019) (.lf 16751221 16947643))) (.lf 22615726 22615726))) (.spC (.spT (.lf 28400906 28400906) (.lf 31053288 31452735)) (.spT (.lf 28363436 28363436) (.lf 31022933 31407203))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15415911 15415911) (.lf 16739835 16934230)) (.spT (.lf 15405845 15405845) (.lf 16731693 16926089))) (.lf 22586098 22586098)) (.spT (.spC (.spT (.lf 15395822 15395822) (.lf 16718519 16915295)) (.spT (.lf 15385840 15385840) (.lf 16710348 16907123))) (.lf 22556717 22556717))) (.spC (.spT (.lf 28326278 28326278) (.lf 30992637 31383939)) (.spT (.lf 28289430 28289430) (.lf 30932105 31323406)))) (.spT (.spC (.spT (.spC (.spT (.lf 15375900 15375900) (.lf 16699006 16890391)) (.spT (.lf 15366001 15366001) (.lf 16690884 16882269))) (.lf 22527581 22527581)) (.spT (.spC (.spT (.lf 15356144 15356144) (.lf 16677742 16871502)) (.spT (.lf 15346329 15346329) (.lf 16669591 16863350))) (.lf 22498688 22498688))) (.spC (.spT (.lf 28252889 28252889) (.lf 30901949 31285818)) (.spT (.lf 28216653 28216653) (.lf 30871757 31240529)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15336554 15336554) (.lf 16653402 16847394)) (.spT (.lf 15326820 15326820) (.lf 16653402 16839255))) (.lf 22470036 22470036)) (.spT (.spC (.spT (.lf 15317127 15317127) (.lf 16637171 16831189)) (.spT (.lf 15307475 15307475) (.lf 16620907 16814926))) (.lf 22441624 22441624))) (.spC (.spT (.lf 28180720 28180720) (.lf 30841834 31210440)) (.spT (.lf 28145087 28145087) (.lf 30781596 31150202)))) (.spT (.spC (.spT (.spC (.spT (.lf 15297863 15297863) (.lf 16617752 16800656)) (.spT (.lf 15288292 15288292) (.lf 16609670 16800656))) (.lf 22413451 22413451)) (.spT (.spC (.spT (.lf 15278761 15278761) (.lf 16596592 16781858)) (.spT (.lf 15269270 15269270) (.lf 16596592 16781858))) (.lf 22385513 22385513))) (.spC (.spT (.lf 28109753 28109753) (.lf 30751587 31122784)) (.spT (.lf 28074715 28074715) (.lf 30706519 31077716))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15259818 15259818) (.lf 16572324 16766787)) (.spT (.lf 15250407 15250407) (.lf 16572324 16750587))) (.lf 22357810 22357810)) (.spT (.spC (.spT (.lf 15241035 15241035) (.lf 16556172 16734477)) (.spT (.lf 15231703 15231703) (.lf 16556172 16734477))) (.lf 22330339 22330339))) (.spC (.spT (.lf 28039971 28039971) (.lf 30676693 31037092)) (.spT (.lf 28005519 28005519) (.lf 30646720 31007120)))) (.spT (.spC (.spT (.spC (.spT (.lf 15222410 15222410) (.lf 16528840 16716105)) (.spT (.lf 15213157 15213157) (.lf 16528840 16716105))) (.lf 22303100 22303100)) (.spT (.spC (.spT (.lf 15203942 15203942) (.lf 16515814 16700159)) (.spT (.lf 15194766 15194766) (.lf 16507746 16684022))) (.lf 22276090 22276090))) (.spC (.spT (.lf 27971357 27971357) (.lf 30593876 30967473)) (.spT (.lf 27937483 27937483) (.lf 30564058 30922745)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15185629 15185629) (.lf 16499804 16684465)) (.spT (.lf 15176531 15176531) (.lf 16491744 16668344))) (.lf 22249308 22249308)) (.spT (.spC (.spT (.lf 15167472 15167472) (.lf 16480597 16652239)) (.spT (.lf 15158450 15158450) (.lf 16464565 16652239))) (.lf 22222752 22222752))) (.spC (.spT (.lf 27903894 27903894) (.lf 30527532 30886048)) (.spT (.lf 27870590 27870590) (.lf 30512619 30856221)))) (.spT (.spC (.spT (.spC (.spT (.lf 15149467 15149467) (.lf 16464487 16633063)) (.spT (.lf 15140522 15140522) (.lf 16448471 16633063))) (.lf 22196422 22196422)) (.spT (.spC (.spT (.lf 15131615 15131615) (.lf 16443522 16625301)) (.spT (.lf 15122746 15122746) (.lf 16427448 16609227))) (.lf 22170314 22170314))) (.spC (.spT (.lf 27837567 27837567) (.lf 30474792 30818358)) (.spT (.lf 27804824 27804824) (.lf 30430282 30773847))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15113915 15113915) (.lf 16424290 16593129)) (.spT (.lf 15105121 15105121) (.lf 16416302 16593129))) (.lf 22144427 22144427)) (.spT (.spC (.spT (.lf 15096365 15096365) (.lf 16403377 16585386)) (.spT (.lf 15087646 15087646) (.lf 16403377 16569351))) (.lf 22118761 22118761))) (.spC (.spT (.lf 27772358 27772358) (.lf 30393581 30743981)) (.spT (.lf 27740169 27740169) (.lf 30363885 30699437)))) (.spT (.spC (.spT (.spC (.spT (.lf 15078965 15078965) (.lf 16384251 16553351)) (.spT (.lf 15070320 15070320) (.lf 16384251 16553351))) (.lf 22093314 22093314)) (.spT (.spC (.spT (.lf 15061713 15061713) (.lf 16363388 16545627)) (.spT (.lf 15053142 15053142) (.lf 16363388 16529631))) (.lf 22068083 22068083))) (.spC (.spT (.lf 27708254 27708254) (.lf 30334298 30669705)) (.spT (.lf 27676611 27676611) (.lf 30289863 30625270)))))) = true) :=
  ⟨c4_B0c_sub_173, c4_B0c_sub_174, c4_B0c_sub_175⟩
