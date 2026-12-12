-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P01_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:31:41.542542+00:00
-- url     : https://prove2.me/submissions/5e10bc24-2222-4b1d-bdff-c82fd3d754d2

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_31_p0 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 94909838 98727976) (.lf 94909838 98727976)) (.lf 110944834 116063106)) (.spT (.spC (.lf 94724648 98437084) (.lf 94724648 98437084)) (.lf 110728356 115738389))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_31_p1 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 94586094 98246282) (.lf 94586094 98246282)) (.lf 110566393 115522281)) (.spT (.spC (.lf 94108221 98092755) (.lf 94108221 98092755)) (.lf 110512406 115360319))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_31_p2 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 94062516 97616201) (.lf 94062516 97616201)) (.lf 110458734 115306858)) (.spT (.spC (.lf 94062516 97562266) (.lf 94062516 97562266)) (.lf 129813885 129813885))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_31_p3 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 94062493 97562270) (.lf 94062493 97562270)) (.lf 129901275 129901275)) (.spT (.spC (.lf 94108445 97553628) (.lf 94108445 97553628)) (.lf 130019103 130019103))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_31_p4 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 93766763 97588818) (.lf 93766763 97588818)) (.lf 130162737 130162737)) (.spT (.spC (.lf 93858377 97679588) (.lf 93858377 97679588)) (.lf 130328339 130328339))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_31_p5 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 93950080 97337496) (.lf 93950080 97337496)) (.lf 130512713 130512713)) (.spT (.spC (.spT (.lf 87069341 87069341) (.lf 94041829 97556961)) (.spT (.lf 87086529 87086529) (.lf 94087770 97602902))) (.lf 130713177 130713177))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_31_p6 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 87107580 87107580) (.lf 94133578 97593141)) (.spT (.lf 87132248 87132248) (.lf 94179586 97685158))) (.lf 130927469 130927469)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_31_p7 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 87160309 87160309) (.lf 94271536 97729460)) (.spT (.lf 87191554 87191554) (.lf 94271536 97775536))) (.lf 131153669 131153669)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_31_p8 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 87225787 87225787) (.lf 94363756 97819876)) (.spT (.lf 87262829 87262829) (.lf 94409899 97866019))) (.lf 131390141 131390141)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_31_p9 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 87302513 87302513) (.lf 94455840 97910316)) (.spT (.lf 87344681 87344681) (.lf 94548263 97956527))) (.lf 131635487 131635487)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_31 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 94909838 98727976) (.lf 94909838 98727976)) (.lf 110944834 116063106)) (.spT (.spC (.lf 94724648 98437084) (.lf 94724648 98437084)) (.lf 110728356 115738389))) (.spC (.spT (.spC (.lf 94586094 98246282) (.lf 94586094 98246282)) (.lf 110566393 115522281)) (.spT (.spC (.lf 94108221 98092755) (.lf 94108221 98092755)) (.lf 110512406 115360319)))) (.spC (.spC (.spT (.spC (.lf 94062516 97616201) (.lf 94062516 97616201)) (.lf 110458734 115306858)) (.spT (.spC (.lf 94062516 97562266) (.lf 94062516 97562266)) (.lf 129813885 129813885))) (.spC (.spT (.spC (.lf 94062493 97562270) (.lf 94062493 97562270)) (.lf 129901275 129901275)) (.spT (.spC (.lf 94108445 97553628) (.lf 94108445 97553628)) (.lf 130019103 130019103))))) (.spC (.spC (.spC (.spT (.spC (.lf 93766763 97588818) (.lf 93766763 97588818)) (.lf 130162737 130162737)) (.spT (.spC (.lf 93858377 97679588) (.lf 93858377 97679588)) (.lf 130328339 130328339))) (.spC (.spT (.spC (.lf 93950080 97337496) (.lf 93950080 97337496)) (.lf 130512713 130512713)) (.spT (.spC (.spT (.lf 87069341 87069341) (.lf 94041829 97556961)) (.spT (.lf 87086529 87086529) (.lf 94087770 97602902))) (.lf 130713177 130713177)))) (.spC (.spC (.spT (.spC (.spT (.lf 87107580 87107580) (.lf 94133578 97593141)) (.spT (.lf 87132248 87132248) (.lf 94179586 97685158))) (.lf 130927469 130927469)) (.spT (.spC (.spT (.lf 87160309 87160309) (.lf 94271536 97729460)) (.spT (.lf 87191554 87191554) (.lf 94271536 97775536))) (.lf 131153669 131153669))) (.spC (.spT (.spC (.spT (.lf 87225787 87225787) (.lf 94363756 97819876)) (.spT (.lf 87262829 87262829) (.lf 94409899 97866019))) (.lf 131390141 131390141)) (.spT (.spC (.spT (.lf 87302513 87302513) (.lf 94455840 97910316)) (.spT (.lf 87344681 87344681) (.lf 94548263 97956527))) (.lf 131635487 131635487)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) c4_B0b_sub_31_p0 c4_B0b_sub_31_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) c4_B0b_sub_31_p2 c4_B0b_sub_31_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) c4_B0b_sub_31_p4 c4_B0b_sub_31_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) c4_B0b_sub_31_p6 c4_B0b_sub_31_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) c4_B0b_sub_31_p8 c4_B0b_sub_31_p9))))

private theorem c4_B0b_sub_32_p0 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 174787342 185834747) (.lf 174787342 185834747)) (.lf 246744323 246744323)) (.spT (.spC (.lf 175299914 186234727) (.lf 175299914 186234727)) (.lf 247605778 247605778))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_32_p1 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 175175030 185891282) (.lf 175175030 185891282)) (.lf 248679783 248679783)) (.spT (.spC (.spT (.lf 164094681 164094681) (.lf 175946097 186783178)) (.spT (.lf 164359054 164359054) (.lf 176375863 187041038))) (.lf 249890825 249890825))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_32_p2 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 164647488 164647488) (.lf 176719080 187449171)) (.spT (.lf 164956128 164956128) (.lf 177064572 187708290))) (.lf 251190723 251190723)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_32_p3 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 165281779 165281779) (.lf 177410064 188137162)) (.spT (.lf 165621770 165621770) (.lf 177930837 188484344))) (.lf 252547748 252547748)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_32_p4 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 165973863 165973863) (.lf 178364828 188968249)) (.spT (.lf 166336167 166336167) (.lf 178801142 189404562))) (.lf 253940485 253940485)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_32_p5 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 166707080 166707080) (.lf 179149722 189803598)) (.spT (.lf 167085241 167085241) (.lf 179676117 190242261))) (.lf 255354199 255354199)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_32 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 174787342 185834747) (.lf 174787342 185834747)) (.lf 246744323 246744323)) (.spT (.spC (.lf 175299914 186234727) (.lf 175299914 186234727)) (.lf 247605778 247605778))) (.spC (.spT (.spC (.lf 175175030 185891282) (.lf 175175030 185891282)) (.lf 248679783 248679783)) (.spT (.spC (.spT (.lf 164094681 164094681) (.lf 175946097 186783178)) (.spT (.lf 164359054 164359054) (.lf 176375863 187041038))) (.lf 249890825 249890825)))) (.spC (.spC (.spT (.spC (.spT (.lf 164647488 164647488) (.lf 176719080 187449171)) (.spT (.lf 164956128 164956128) (.lf 177064572 187708290))) (.lf 251190723 251190723)) (.spT (.spC (.spT (.lf 165281779 165281779) (.lf 177410064 188137162)) (.spT (.lf 165621770 165621770) (.lf 177930837 188484344))) (.lf 252547748 252547748))) (.spC (.spT (.spC (.spT (.lf 165973863 165973863) (.lf 178364828 188968249)) (.spT (.lf 166336167 166336167) (.lf 178801142 189404562))) (.lf 253940485 253940485)) (.spT (.spC (.spT (.lf 166707080 166707080) (.lf 179149722 189803598)) (.spT (.lf 167085241 167085241) (.lf 179676117 190242261))) (.lf 255354199 255354199))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B0b_sub_32_p0 c4_B0b_sub_32_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) c4_B0b_sub_32_p2 c4_B0b_sub_32_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) c4_B0b_sub_32_p4 c4_B0b_sub_32_p5)))

private theorem c4_B0b_sub_33_p0 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 299271621 329988338) (.lf 329520580 366673246)) (.spT (.lf 300671424 331347877) (.lf 331775364 368283806))) (.spC (.lf 450479603 518817482) (.lf 450479603 518817482))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_33_p1 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 302292020 332439078) (.lf 333563608 370225581)) (.spT (.lf 304217447 334159578) (.lf 335688217 372186758))) (.spC (.lf 457123844 524940696) (.lf 457123844 524940696))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_33_p2 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 306156806 335864004) (.lf 337828199 374133605)) (.spT (.lf 308106849 337772020) (.lf 339979971 376285377))) (.lf 462968146 530992264)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_33_p3 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 310219285 339639936) (.lf 342310936 378417347)) (.spT (.lf 311675077 341723009) (.lf 344660128 380766539))) (.lf 470932343 537603119)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_33 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 299271621 329988338) (.lf 329520580 366673246)) (.spT (.lf 300671424 331347877) (.lf 331775364 368283806))) (.spC (.lf 450479603 518817482) (.lf 450479603 518817482))) (.spT (.spC (.spT (.lf 302292020 332439078) (.lf 333563608 370225581)) (.spT (.lf 304217447 334159578) (.lf 335688217 372186758))) (.spC (.lf 457123844 524940696) (.lf 457123844 524940696)))) (.spC (.spT (.spC (.spT (.lf 306156806 335864004) (.lf 337828199 374133605)) (.spT (.lf 308106849 337772020) (.lf 339979971 376285377))) (.lf 462968146 530992264)) (.spT (.spC (.spT (.lf 310219285 339639936) (.lf 342310936 378417347)) (.spT (.lf 311675077 341723009) (.lf 344660128 380766539))) (.lf 470932343 537603119)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B0b_sub_33_p0 c4_B0b_sub_33_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) c4_B0b_sub_33_p2 c4_B0b_sub_33_p3))

private theorem c4_B0b_sub_34_p0 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 568724593 678357511) (.lf 624864789 758906488)) (.spT (.lf 577680886 686314389) (.lf 634705179 768131854))) (.spC (.lf 853257075 1113767063) (.lf 853257075 1113767063))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_34_p1 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 583980081 694579289) (.lf 644391813 777645421)) (.spT (.lf 592601834 702866577) (.lf 653905472 787159080))) (.spC (.lf 879921359 1135885088) (.lf 879921359 1135885088))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_34 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 568724593 678357511) (.lf 624864789 758906488)) (.spT (.lf 577680886 686314389) (.lf 634705179 768131854))) (.spC (.lf 853257075 1113767063) (.lf 853257075 1113767063))) (.spT (.spC (.spT (.lf 583980081 694579289) (.lf 644391813 777645421)) (.spT (.lf 592601834 702866577) (.lf 653905472 787159080))) (.spC (.lf 879921359 1135885088) (.lf 879921359 1135885088)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B0b_sub_34_p0 c4_B0b_sub_34_p1)

theorem c4_B0b_sub_35 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1064831341 1489613177) (.lf 1064831341 1489613177)) (.lf 1169943448 1699837390)) (.spT (.lf 1098568572 1527133176) (.lf 1207010963 1734588186))) (.spC (.lf 1588802119 2656557608) (.lf 1588802119 2656557608))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_bot_s0_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0b_sub_37_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 16178956 16178956) (.lf 18226189 18544799)) (.spT (.lf 16132005 16132005) (.lf 18190626 18500345))) (.spT (.lf 16062255 16062255) (.lf 18128662 18429551))) (.spC (.lf 26955308 27450096) (.lf 26955308 27450096))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_37_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩ ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15970495 15970495) (.lf 18031584 18342041)) (.spT (.lf 15880124 15880124) (.lf 17943625 18245286))) (.spC (.lf 26758649 27252795) (.lf 26758649 27252795))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_37_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15791109 15791109) (.lf 17856645 18167892)) (.spT (.lf 15703421 15703421) (.lf 17778478 18081041))) (.spC (.lf 26637362 27130828) (.lf 26637362 27130828))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_37_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15617030 15617030) (.lf 17691864 17992952)) (.spT (.lf 15531906 15531906) (.lf 17614230 17906693))) (.spC (.lf 26455891 26937957) (.lf 26455891 26937957))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_37_p4 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15448024 15448024) (.lf 17528338 17828289)) (.spT (.lf 15365354 15365354) (.lf 17451609 17743034))) (.spC (.lf 26361379 26832508) (.lf 26530066 26530066))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_37_p5 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15283872 15283872) (.lf 17366586 17667121)) (.spT (.lf 15203551 15203551) (.lf 17290380 17590914))) (.spC (.lf 26181788 26652334) (.spT (.lf 24151530 24151530) (.lf 26143436 26639550)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_37_p6 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15124368 15124368) (.lf 19602391 19602391)) (.spT (.lf 15046297 15046297) (.lf 19528342 19528342))) (.spC (.lf 26003763 26558159) (.spT (.lf 24010386 24010386) (.lf 26016460 26494673)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_37_p7 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14969316 14969316) (.lf 19455370 19455370)) (.spT (.lf 14893402 14893402) (.lf 19383453 19383453))) (.spC (.spT (.lf 23941424 23941424) (.lf 25940197 26432540)) (.spT (.lf 23873504 23873504) (.lf 25864496 26356839)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_37 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16178956 16178956) (.lf 18226189 18544799)) (.spT (.lf 16132005 16132005) (.lf 18190626 18500345))) (.spT (.lf 16062255 16062255) (.lf 18128662 18429551))) (.spC (.lf 26955308 27450096) (.lf 26955308 27450096))) (.spT (.spC (.spT (.lf 15970495 15970495) (.lf 18031584 18342041)) (.spT (.lf 15880124 15880124) (.lf 17943625 18245286))) (.spC (.lf 26758649 27252795) (.lf 26758649 27252795)))) (.spC (.spT (.spC (.spT (.lf 15791109 15791109) (.lf 17856645 18167892)) (.spT (.lf 15703421 15703421) (.lf 17778478 18081041))) (.spC (.lf 26637362 27130828) (.lf 26637362 27130828))) (.spT (.spC (.spT (.lf 15617030 15617030) (.lf 17691864 17992952)) (.spT (.lf 15531906 15531906) (.lf 17614230 17906693))) (.spC (.lf 26455891 26937957) (.lf 26455891 26937957))))) (.spC (.spC (.spT (.spC (.spT (.lf 15448024 15448024) (.lf 17528338 17828289)) (.spT (.lf 15365354 15365354) (.lf 17451609 17743034))) (.spC (.lf 26361379 26832508) (.lf 26530066 26530066))) (.spT (.spC (.spT (.lf 15283872 15283872) (.lf 17366586 17667121)) (.spT (.lf 15203551 15203551) (.lf 17290380 17590914))) (.spC (.lf 26181788 26652334) (.spT (.lf 24151530 24151530) (.lf 26143436 26639550))))) (.spC (.spT (.spC (.spT (.lf 15124368 15124368) (.lf 19602391 19602391)) (.spT (.lf 15046297 15046297) (.lf 19528342 19528342))) (.spC (.lf 26003763 26558159) (.spT (.lf 24010386 24010386) (.lf 26016460 26494673)))) (.spT (.spC (.spT (.lf 14969316 14969316) (.lf 19455370 19455370)) (.spT (.lf 14893402 14893402) (.lf 19383453 19383453))) (.spC (.spT (.lf 23941424 23941424) (.lf 25940197 26432540)) (.spT (.lf 23873504 23873504) (.lf 25864496 26356839))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩) (by decide +kernel) c4_B0b_sub_37_p0 c4_B0b_sub_37_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩) (by decide +kernel) c4_B0b_sub_37_p2 c4_B0b_sub_37_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩) (by decide +kernel) c4_B0b_sub_37_p4 c4_B0b_sub_37_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩) (by decide +kernel) c4_B0b_sub_37_p6 c4_B0b_sub_37_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 94909838 98727976) (.lf 94909838 98727976)) (.lf 110944834 116063106)) (.spT (.spC (.lf 94724648 98437084) (.lf 94724648 98437084)) (.lf 110728356 115738389))) (.spC (.spT (.spC (.lf 94586094 98246282) (.lf 94586094 98246282)) (.lf 110566393 115522281)) (.spT (.spC (.lf 94108221 98092755) (.lf 94108221 98092755)) (.lf 110512406 115360319)))) (.spC (.spC (.spT (.spC (.lf 94062516 97616201) (.lf 94062516 97616201)) (.lf 110458734 115306858)) (.spT (.spC (.lf 94062516 97562266) (.lf 94062516 97562266)) (.lf 129813885 129813885))) (.spC (.spT (.spC (.lf 94062493 97562270) (.lf 94062493 97562270)) (.lf 129901275 129901275)) (.spT (.spC (.lf 94108445 97553628) (.lf 94108445 97553628)) (.lf 130019103 130019103))))) (.spC (.spC (.spC (.spT (.spC (.lf 93766763 97588818) (.lf 93766763 97588818)) (.lf 130162737 130162737)) (.spT (.spC (.lf 93858377 97679588) (.lf 93858377 97679588)) (.lf 130328339 130328339))) (.spC (.spT (.spC (.lf 93950080 97337496) (.lf 93950080 97337496)) (.lf 130512713 130512713)) (.spT (.spC (.spT (.lf 87069341 87069341) (.lf 94041829 97556961)) (.spT (.lf 87086529 87086529) (.lf 94087770 97602902))) (.lf 130713177 130713177)))) (.spC (.spC (.spT (.spC (.spT (.lf 87107580 87107580) (.lf 94133578 97593141)) (.spT (.lf 87132248 87132248) (.lf 94179586 97685158))) (.lf 130927469 130927469)) (.spT (.spC (.spT (.lf 87160309 87160309) (.lf 94271536 97729460)) (.spT (.lf 87191554 87191554) (.lf 94271536 97775536))) (.lf 131153669 131153669))) (.spC (.spT (.spC (.spT (.lf 87225787 87225787) (.lf 94363756 97819876)) (.spT (.lf 87262829 87262829) (.lf 94409899 97866019))) (.lf 131390141 131390141)) (.spT (.spC (.spT (.lf 87302513 87302513) (.lf 94455840 97910316)) (.spT (.lf 87344681 87344681) (.lf 94548263 97956527))) (.lf 131635487 131635487)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 174787342 185834747) (.lf 174787342 185834747)) (.lf 246744323 246744323)) (.spT (.spC (.lf 175299914 186234727) (.lf 175299914 186234727)) (.lf 247605778 247605778))) (.spC (.spT (.spC (.lf 175175030 185891282) (.lf 175175030 185891282)) (.lf 248679783 248679783)) (.spT (.spC (.spT (.lf 164094681 164094681) (.lf 175946097 186783178)) (.spT (.lf 164359054 164359054) (.lf 176375863 187041038))) (.lf 249890825 249890825)))) (.spC (.spC (.spT (.spC (.spT (.lf 164647488 164647488) (.lf 176719080 187449171)) (.spT (.lf 164956128 164956128) (.lf 177064572 187708290))) (.lf 251190723 251190723)) (.spT (.spC (.spT (.lf 165281779 165281779) (.lf 177410064 188137162)) (.spT (.lf 165621770 165621770) (.lf 177930837 188484344))) (.lf 252547748 252547748))) (.spC (.spT (.spC (.spT (.lf 165973863 165973863) (.lf 178364828 188968249)) (.spT (.lf 166336167 166336167) (.lf 178801142 189404562))) (.lf 253940485 253940485)) (.spT (.spC (.spT (.lf 166707080 166707080) (.lf 179149722 189803598)) (.spT (.lf 167085241 167085241) (.lf 179676117 190242261))) (.lf 255354199 255354199))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 299271621 329988338) (.lf 329520580 366673246)) (.spT (.lf 300671424 331347877) (.lf 331775364 368283806))) (.spC (.lf 450479603 518817482) (.lf 450479603 518817482))) (.spT (.spC (.spT (.lf 302292020 332439078) (.lf 333563608 370225581)) (.spT (.lf 304217447 334159578) (.lf 335688217 372186758))) (.spC (.lf 457123844 524940696) (.lf 457123844 524940696)))) (.spC (.spT (.spC (.spT (.lf 306156806 335864004) (.lf 337828199 374133605)) (.spT (.lf 308106849 337772020) (.lf 339979971 376285377))) (.lf 462968146 530992264)) (.spT (.spC (.spT (.lf 310219285 339639936) (.lf 342310936 378417347)) (.spT (.lf 311675077 341723009) (.lf 344660128 380766539))) (.lf 470932343 537603119)))) = true) ∧
    (evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 568724593 678357511) (.lf 624864789 758906488)) (.spT (.lf 577680886 686314389) (.lf 634705179 768131854))) (.spC (.lf 853257075 1113767063) (.lf 853257075 1113767063))) (.spT (.spC (.spT (.lf 583980081 694579289) (.lf 644391813 777645421)) (.spT (.lf 592601834 702866577) (.lf 653905472 787159080))) (.spC (.lf 879921359 1135885088) (.lf 879921359 1135885088)))) = true) ∧
    (evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1064831341 1489613177) (.lf 1064831341 1489613177)) (.lf 1169943448 1699837390)) (.spT (.lf 1098568572 1527133176) (.lf 1207010963 1734588186))) (.spC (.lf 1588802119 2656557608) (.lf 1588802119 2656557608))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16178956 16178956) (.lf 18226189 18544799)) (.spT (.lf 16132005 16132005) (.lf 18190626 18500345))) (.spT (.lf 16062255 16062255) (.lf 18128662 18429551))) (.spC (.lf 26955308 27450096) (.lf 26955308 27450096))) (.spT (.spC (.spT (.lf 15970495 15970495) (.lf 18031584 18342041)) (.spT (.lf 15880124 15880124) (.lf 17943625 18245286))) (.spC (.lf 26758649 27252795) (.lf 26758649 27252795)))) (.spC (.spT (.spC (.spT (.lf 15791109 15791109) (.lf 17856645 18167892)) (.spT (.lf 15703421 15703421) (.lf 17778478 18081041))) (.spC (.lf 26637362 27130828) (.lf 26637362 27130828))) (.spT (.spC (.spT (.lf 15617030 15617030) (.lf 17691864 17992952)) (.spT (.lf 15531906 15531906) (.lf 17614230 17906693))) (.spC (.lf 26455891 26937957) (.lf 26455891 26937957))))) (.spC (.spC (.spT (.spC (.spT (.lf 15448024 15448024) (.lf 17528338 17828289)) (.spT (.lf 15365354 15365354) (.lf 17451609 17743034))) (.spC (.lf 26361379 26832508) (.lf 26530066 26530066))) (.spT (.spC (.spT (.lf 15283872 15283872) (.lf 17366586 17667121)) (.spT (.lf 15203551 15203551) (.lf 17290380 17590914))) (.spC (.lf 26181788 26652334) (.spT (.lf 24151530 24151530) (.lf 26143436 26639550))))) (.spC (.spT (.spC (.spT (.lf 15124368 15124368) (.lf 19602391 19602391)) (.spT (.lf 15046297 15046297) (.lf 19528342 19528342))) (.spC (.lf 26003763 26558159) (.spT (.lf 24010386 24010386) (.lf 26016460 26494673)))) (.spT (.spC (.spT (.lf 14969316 14969316) (.lf 19455370 19455370)) (.spT (.lf 14893402 14893402) (.lf 19383453 19383453))) (.spC (.spT (.lf 23941424 23941424) (.lf 25940197 26432540)) (.spT (.lf 23873504 23873504) (.lf 25864496 26356839))))))) = true) :=
  ⟨c4_B0b_sub_31, c4_B0b_sub_32, c4_B0b_sub_33, c4_B0b_sub_34, c4_B0b_sub_35, c4_B0b_bot_s0_3, c4_B0b_sub_37⟩
