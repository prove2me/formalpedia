-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P04_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:27:55.18965+00:00
-- url     : https://prove2.me/submissions/0be7e95d-8a36-4ed6-bba2-b6223b3de408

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_86_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 219680668 219680668) (.lf 225613293 258355490)) (.spT (.lf 215881750 215881750) (.lf 221903983 253337012))) (.spC (.lf 305666494 354522772) (.lf 305666494 354522772))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_86_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 212590266 212590266) (.lf 218689808 249119235)) (.spT (.lf 209729317 209729317) (.lf 215929645 245297471))) (.spC (.lf 297437012 342752443) (.lf 297437012 342752443))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_86_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 207236897 207236897) (.lf 213451404 243084109)) (.spT (.lf 205062458 205062458) (.lf 210974211 240813350))) (.lf 291517527 334708540)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_86_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 203164384 203164384) (.lf 208569504 238560246)) (.spT (.lf 201508101 201508101) (.lf 206239684 236230426))) (.lf 285250958 329243128)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_86_p4 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 200064652 200064652) (.lf 204564062 234932111)) (.spT (.lf 198809602 198809602) (.lf 202973671 233540518))) (.lf 280558284 325095942)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_86_p5 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 197722195 197722195) (.lf 201987397 231876078)) (.spT (.lf 196784685 196784685) (.lf 201396791 230497997))) (.lf 276898947 320893667)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_86_p6 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 195981814 195981814) (.lf 200808464 229335297)) (.spT (.lf 195300394 195300394) (.lf 200319165 228258838))) (.lf 275747786 317833320)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_86_p7 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 194728970 194728970) (.lf 200049177 227351908)) (.spT (.lf 194257544 194257544) (.lf 199756992 226572749))) (.lf 297606963 297606963)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_86 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 219680668 219680668) (.lf 225613293 258355490)) (.spT (.lf 215881750 215881750) (.lf 221903983 253337012))) (.spC (.lf 305666494 354522772) (.lf 305666494 354522772))) (.spT (.spC (.spT (.lf 212590266 212590266) (.lf 218689808 249119235)) (.spT (.lf 209729317 209729317) (.lf 215929645 245297471))) (.spC (.lf 297437012 342752443) (.lf 297437012 342752443)))) (.spC (.spT (.spC (.spT (.lf 207236897 207236897) (.lf 213451404 243084109)) (.spT (.lf 205062458 205062458) (.lf 210974211 240813350))) (.lf 291517527 334708540)) (.spT (.spC (.spT (.lf 203164384 203164384) (.lf 208569504 238560246)) (.spT (.lf 201508101 201508101) (.lf 206239684 236230426))) (.lf 285250958 329243128)))) (.spC (.spC (.spT (.spC (.spT (.lf 200064652 200064652) (.lf 204564062 234932111)) (.spT (.lf 198809602 198809602) (.lf 202973671 233540518))) (.lf 280558284 325095942)) (.spT (.spC (.spT (.lf 197722195 197722195) (.lf 201987397 231876078)) (.spT (.lf 196784685 196784685) (.lf 201396791 230497997))) (.lf 276898947 320893667))) (.spC (.spT (.spC (.spT (.lf 195981814 195981814) (.lf 200808464 229335297)) (.spT (.lf 195300394 195300394) (.lf 200319165 228258838))) (.lf 275747786 317833320)) (.spT (.spC (.spT (.lf 194728970 194728970) (.lf 200049177 227351908)) (.spT (.lf 194257544 194257544) (.lf 199756992 226572749))) (.lf 297606963 297606963))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B2a_sub_86_p0 c4_B2a_sub_86_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B2a_sub_86_p2 c4_B2a_sub_86_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B2a_sub_86_p4 c4_B2a_sub_86_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B2a_sub_86_p6 c4_B2a_sub_86_p7)))

private theorem c4_B2a_sub_87_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 386093705 454240930) (.lf 426034433 504166840)) (.spT (.lf 376508571 439199149) (.lf 414564276 487780900))) (.spC (.lf 574843042 696974731) (.lf 574843042 696974731))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_87_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 369195705 427810961) (.lf 407388364 475551785)) (.spT (.lf 362140801 420109470) (.lf 400466717 466257002))) (.spC (.lf 555020868 660187634) (.lf 555020868 660187634))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_87_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 357270753 416751347) (.lf 394229797 461410191)) (.spT (.lf 351319076 411298813) (.lf 388499713 456826123))) (.spC (.lf 540365601 642878850) (.lf 540365601 642878850))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_87_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 349969429 407126771) (.lf 386173163 452381439)) (.spT (.lf 348532457 403817828) (.lf 385418181 448984021))) (.lf 529717563 630585093)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_87 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 386093705 454240930) (.lf 426034433 504166840)) (.spT (.lf 376508571 439199149) (.lf 414564276 487780900))) (.spC (.lf 574843042 696974731) (.lf 574843042 696974731))) (.spT (.spC (.spT (.lf 369195705 427810961) (.lf 407388364 475551785)) (.spT (.lf 362140801 420109470) (.lf 400466717 466257002))) (.spC (.lf 555020868 660187634) (.lf 555020868 660187634)))) (.spC (.spT (.spC (.spT (.lf 357270753 416751347) (.lf 394229797 461410191)) (.spT (.lf 351319076 411298813) (.lf 388499713 456826123))) (.spC (.lf 540365601 642878850) (.lf 540365601 642878850))) (.spT (.spC (.spT (.lf 349969429 407126771) (.lf 386173163 452381439)) (.spT (.lf 348532457 403817828) (.lf 385418181 448984021))) (.lf 529717563 630585093)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B2a_sub_87_p0 c4_B2a_sub_87_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B2a_sub_87_p2 c4_B2a_sub_87_p3))

private theorem c4_B2a_sub_88_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 724472338 902622123) (.lf 724472338 902622123)) (.lf 795986775 1005229794)) (.spT (.lf 699374380 854097023) (.lf 770063834 951859033))) (.spC (.lf 1057774046 1388487370) (.lf 1043312291 1351300001))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_88_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 686037461 827606683) (.lf 757006854 919275482)) (.spT (.lf 670129346 815132041) (.lf 739453072 906841553))) (.spC (.lf 1022887057 1284437493) (.lf 1022887057 1284437493))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_88 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 724472338 902622123) (.lf 724472338 902622123)) (.lf 795986775 1005229794)) (.spT (.lf 699374380 854097023) (.lf 770063834 951859033))) (.spC (.lf 1057774046 1388487370) (.lf 1043312291 1351300001))) (.spT (.spC (.spT (.lf 686037461 827606683) (.lf 757006854 919275482)) (.spT (.lf 670129346 815132041) (.lf 739453072 906841553))) (.spC (.lf 1022887057 1284437493) (.lf 1022887057 1284437493)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B2a_sub_88_p0 c4_B2a_sub_88_p1)

private theorem c4_B2a_sub_89_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.spC (.lf 1313864156 1811294371) (.lf 1313864156 1811294371)) (.spC (.lf 1549685927 2246441688) (.lf 1549685927 2246441688))) (.spT (.lf 1273746166 1666916756) (.lf 1513253992 2058838653))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_89_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.spC (.lf 1778133446 2698670955) (.lf 1778133446 2698670955)) (.spC (.lf 1987541724 3165247293) (.lf 1987541724 3165247293))) (.spT (.lf 1726685758 2444838900) (.lf 1834155826 2645449694))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_89 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1313864156 1811294371) (.lf 1313864156 1811294371)) (.spC (.lf 1549685927 2246441688) (.lf 1549685927 2246441688))) (.spT (.lf 1273746166 1666916756) (.lf 1513253992 2058838653))) (.spC (.spT (.spC (.lf 1778133446 2698670955) (.lf 1778133446 2698670955)) (.spC (.lf 1987541724 3165247293) (.lf 1987541724 3165247293))) (.spT (.lf 1726685758 2444838900) (.lf 1834155826 2645449694)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B2a_sub_89_p0 c4_B2a_sub_89_p1)

theorem c4_B2a_bot_s1_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B2a_sub_91_p0 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17093565 17093565) (.lf 18545115 20519623)) (.spT (.lf 17053702 17053702) (.lf 18508752 20474170))) (.lf 28109289 31169874)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_91_p1 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17014152 17014152) (.lf 18453158 20421889)) (.spT (.lf 16974911 16974911) (.lf 18435208 20385988))) (.lf 28209012 31233803)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_91_p2 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16935975 16935975) (.lf 18408080 20342729)) (.spT (.lf 16897341 16897341) (.lf 18372302 20306950))) (.lf 28112755 31135639)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_91_p3 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16859005 16859005) (.lf 18345337 20265184)) (.spT (.lf 16820965 16820965) (.lf 18291800 20211647))) (.lf 28044187 31031770)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_91_p4 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16783217 16783217) (.lf 18256137 20172546)) (.spT (.lf 16745758 16745758) (.lf 18229447 20136959))) (.lf 27962230 30925461)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_91_p5 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16708585 16708585) (.lf 18202757 20098137)) (.spT (.lf 16671695 16671695) (.lf 18167274 20053784))) (.lf 27880470 30819611)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_91_p6 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16635085 16635085) (.lf 18131734 20010908)) (.spT (.lf 16598752 16598752) (.lf 18105200 19975529))) (.lf 27798782 30736348)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_91_p7 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16562692 16562692) (.lf 18069886 19934396)) (.spT (.lf 16526904 16526904) (.lf 18034593 19899103))) (.lf 27731013 30633689)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_91_p8 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16491383 16491383) (.lf 18000270 19855808)) (.spT (.lf 16456128 16456128) (.lf 17973889 19820634))) (.lf 27637671 30527881)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_91_p9 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16421136 16421136) (.lf 17938818 19781841)) (.spT (.lf 16386404 16386404) (.lf 17903713 19737960))) (.lf 27583744 30450643)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_91_p10 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16351928 16351928) (.lf 17886314 19702267)) (.spT (.lf 16317708 16317708) (.lf 17851312 19658514))) (.lf 27503011 30357344)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_91_p11 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16283739 16283739) (.lf 17816565 19631654)) (.spT (.lf 16250019 16250019) (.lf 17799115 19596754))) (.lf 27422593 30264301)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_91_p12 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16216547 16216547) (.lf 17755913 19550111)) (.spT (.lf 16183318 16183318) (.lf 17721097 19515296))) (.lf 27356032 30174358)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_91_p13 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16150332 16150332) (.lf 17694058 19484540)) (.spT (.lf 16117584 16117584) (.lf 17668139 19441342))) (.lf 27289343 30084349)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_91_p14 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16085074 16085074) (.lf 17657339 19416709)) (.spT (.lf 16052798 16052798) (.lf 17614482 19373851))) (.spC (.lf 27384990 30090656) (.lf 27304761 30063913))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_91_p15 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16020755 16020755) (.lf 17580112 19335660)) (.spT (.lf 15988941 15988941) (.lf 17554448 19309995))) (.spC (.spT (.lf 26286609 26286609) (.lf 27278174 30041135)) (.lf 27251483 29987753))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_91 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17093565 17093565) (.lf 18545115 20519623)) (.spT (.lf 17053702 17053702) (.lf 18508752 20474170))) (.lf 28109289 31169874)) (.spT (.spC (.spT (.lf 17014152 17014152) (.lf 18453158 20421889)) (.spT (.lf 16974911 16974911) (.lf 18435208 20385988))) (.lf 28209012 31233803))) (.spC (.spT (.spC (.spT (.lf 16935975 16935975) (.lf 18408080 20342729)) (.spT (.lf 16897341 16897341) (.lf 18372302 20306950))) (.lf 28112755 31135639)) (.spT (.spC (.spT (.lf 16859005 16859005) (.lf 18345337 20265184)) (.spT (.lf 16820965 16820965) (.lf 18291800 20211647))) (.lf 28044187 31031770)))) (.spC (.spC (.spT (.spC (.spT (.lf 16783217 16783217) (.lf 18256137 20172546)) (.spT (.lf 16745758 16745758) (.lf 18229447 20136959))) (.lf 27962230 30925461)) (.spT (.spC (.spT (.lf 16708585 16708585) (.lf 18202757 20098137)) (.spT (.lf 16671695 16671695) (.lf 18167274 20053784))) (.lf 27880470 30819611))) (.spC (.spT (.spC (.spT (.lf 16635085 16635085) (.lf 18131734 20010908)) (.spT (.lf 16598752 16598752) (.lf 18105200 19975529))) (.lf 27798782 30736348)) (.spT (.spC (.spT (.lf 16562692 16562692) (.lf 18069886 19934396)) (.spT (.lf 16526904 16526904) (.lf 18034593 19899103))) (.lf 27731013 30633689))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16491383 16491383) (.lf 18000270 19855808)) (.spT (.lf 16456128 16456128) (.lf 17973889 19820634))) (.lf 27637671 30527881)) (.spT (.spC (.spT (.lf 16421136 16421136) (.lf 17938818 19781841)) (.spT (.lf 16386404 16386404) (.lf 17903713 19737960))) (.lf 27583744 30450643))) (.spC (.spT (.spC (.spT (.lf 16351928 16351928) (.lf 17886314 19702267)) (.spT (.lf 16317708 16317708) (.lf 17851312 19658514))) (.lf 27503011 30357344)) (.spT (.spC (.spT (.lf 16283739 16283739) (.lf 17816565 19631654)) (.spT (.lf 16250019 16250019) (.lf 17799115 19596754))) (.lf 27422593 30264301)))) (.spC (.spC (.spT (.spC (.spT (.lf 16216547 16216547) (.lf 17755913 19550111)) (.spT (.lf 16183318 16183318) (.lf 17721097 19515296))) (.lf 27356032 30174358)) (.spT (.spC (.spT (.lf 16150332 16150332) (.lf 17694058 19484540)) (.spT (.lf 16117584 16117584) (.lf 17668139 19441342))) (.lf 27289343 30084349))) (.spC (.spT (.spC (.spT (.lf 16085074 16085074) (.lf 17657339 19416709)) (.spT (.lf 16052798 16052798) (.lf 17614482 19373851))) (.spC (.lf 27384990 30090656) (.lf 27304761 30063913))) (.spT (.spC (.spT (.lf 16020755 16020755) (.lf 17580112 19335660)) (.spT (.lf 15988941 15988941) (.lf 17554448 19309995))) (.spC (.spT (.lf 26286609 26286609) (.lf 27278174 30041135)) (.lf 27251483 29987753))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩) (by decide +kernel) c4_B2a_sub_91_p0 c4_B2a_sub_91_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩) (by decide +kernel) c4_B2a_sub_91_p2 c4_B2a_sub_91_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) c4_B2a_sub_91_p4 c4_B2a_sub_91_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) c4_B2a_sub_91_p6 c4_B2a_sub_91_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) c4_B2a_sub_91_p8 c4_B2a_sub_91_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) c4_B2a_sub_91_p10 c4_B2a_sub_91_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) c4_B2a_sub_91_p12 c4_B2a_sub_91_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) c4_B2a_sub_91_p14 c4_B2a_sub_91_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 219680668 219680668) (.lf 225613293 258355490)) (.spT (.lf 215881750 215881750) (.lf 221903983 253337012))) (.spC (.lf 305666494 354522772) (.lf 305666494 354522772))) (.spT (.spC (.spT (.lf 212590266 212590266) (.lf 218689808 249119235)) (.spT (.lf 209729317 209729317) (.lf 215929645 245297471))) (.spC (.lf 297437012 342752443) (.lf 297437012 342752443)))) (.spC (.spT (.spC (.spT (.lf 207236897 207236897) (.lf 213451404 243084109)) (.spT (.lf 205062458 205062458) (.lf 210974211 240813350))) (.lf 291517527 334708540)) (.spT (.spC (.spT (.lf 203164384 203164384) (.lf 208569504 238560246)) (.spT (.lf 201508101 201508101) (.lf 206239684 236230426))) (.lf 285250958 329243128)))) (.spC (.spC (.spT (.spC (.spT (.lf 200064652 200064652) (.lf 204564062 234932111)) (.spT (.lf 198809602 198809602) (.lf 202973671 233540518))) (.lf 280558284 325095942)) (.spT (.spC (.spT (.lf 197722195 197722195) (.lf 201987397 231876078)) (.spT (.lf 196784685 196784685) (.lf 201396791 230497997))) (.lf 276898947 320893667))) (.spC (.spT (.spC (.spT (.lf 195981814 195981814) (.lf 200808464 229335297)) (.spT (.lf 195300394 195300394) (.lf 200319165 228258838))) (.lf 275747786 317833320)) (.spT (.spC (.spT (.lf 194728970 194728970) (.lf 200049177 227351908)) (.spT (.lf 194257544 194257544) (.lf 199756992 226572749))) (.lf 297606963 297606963))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 386093705 454240930) (.lf 426034433 504166840)) (.spT (.lf 376508571 439199149) (.lf 414564276 487780900))) (.spC (.lf 574843042 696974731) (.lf 574843042 696974731))) (.spT (.spC (.spT (.lf 369195705 427810961) (.lf 407388364 475551785)) (.spT (.lf 362140801 420109470) (.lf 400466717 466257002))) (.spC (.lf 555020868 660187634) (.lf 555020868 660187634)))) (.spC (.spT (.spC (.spT (.lf 357270753 416751347) (.lf 394229797 461410191)) (.spT (.lf 351319076 411298813) (.lf 388499713 456826123))) (.spC (.lf 540365601 642878850) (.lf 540365601 642878850))) (.spT (.spC (.spT (.lf 349969429 407126771) (.lf 386173163 452381439)) (.spT (.lf 348532457 403817828) (.lf 385418181 448984021))) (.lf 529717563 630585093)))) = true) ∧
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 724472338 902622123) (.lf 724472338 902622123)) (.lf 795986775 1005229794)) (.spT (.lf 699374380 854097023) (.lf 770063834 951859033))) (.spC (.lf 1057774046 1388487370) (.lf 1043312291 1351300001))) (.spT (.spC (.spT (.lf 686037461 827606683) (.lf 757006854 919275482)) (.spT (.lf 670129346 815132041) (.lf 739453072 906841553))) (.spC (.lf 1022887057 1284437493) (.lf 1022887057 1284437493)))) = true) ∧
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1313864156 1811294371) (.lf 1313864156 1811294371)) (.spC (.lf 1549685927 2246441688) (.lf 1549685927 2246441688))) (.spT (.lf 1273746166 1666916756) (.lf 1513253992 2058838653))) (.spC (.spT (.spC (.lf 1778133446 2698670955) (.lf 1778133446 2698670955)) (.spC (.lf 1987541724 3165247293) (.lf 1987541724 3165247293))) (.spT (.lf 1726685758 2444838900) (.lf 1834155826 2645449694)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17093565 17093565) (.lf 18545115 20519623)) (.spT (.lf 17053702 17053702) (.lf 18508752 20474170))) (.lf 28109289 31169874)) (.spT (.spC (.spT (.lf 17014152 17014152) (.lf 18453158 20421889)) (.spT (.lf 16974911 16974911) (.lf 18435208 20385988))) (.lf 28209012 31233803))) (.spC (.spT (.spC (.spT (.lf 16935975 16935975) (.lf 18408080 20342729)) (.spT (.lf 16897341 16897341) (.lf 18372302 20306950))) (.lf 28112755 31135639)) (.spT (.spC (.spT (.lf 16859005 16859005) (.lf 18345337 20265184)) (.spT (.lf 16820965 16820965) (.lf 18291800 20211647))) (.lf 28044187 31031770)))) (.spC (.spC (.spT (.spC (.spT (.lf 16783217 16783217) (.lf 18256137 20172546)) (.spT (.lf 16745758 16745758) (.lf 18229447 20136959))) (.lf 27962230 30925461)) (.spT (.spC (.spT (.lf 16708585 16708585) (.lf 18202757 20098137)) (.spT (.lf 16671695 16671695) (.lf 18167274 20053784))) (.lf 27880470 30819611))) (.spC (.spT (.spC (.spT (.lf 16635085 16635085) (.lf 18131734 20010908)) (.spT (.lf 16598752 16598752) (.lf 18105200 19975529))) (.lf 27798782 30736348)) (.spT (.spC (.spT (.lf 16562692 16562692) (.lf 18069886 19934396)) (.spT (.lf 16526904 16526904) (.lf 18034593 19899103))) (.lf 27731013 30633689))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16491383 16491383) (.lf 18000270 19855808)) (.spT (.lf 16456128 16456128) (.lf 17973889 19820634))) (.lf 27637671 30527881)) (.spT (.spC (.spT (.lf 16421136 16421136) (.lf 17938818 19781841)) (.spT (.lf 16386404 16386404) (.lf 17903713 19737960))) (.lf 27583744 30450643))) (.spC (.spT (.spC (.spT (.lf 16351928 16351928) (.lf 17886314 19702267)) (.spT (.lf 16317708 16317708) (.lf 17851312 19658514))) (.lf 27503011 30357344)) (.spT (.spC (.spT (.lf 16283739 16283739) (.lf 17816565 19631654)) (.spT (.lf 16250019 16250019) (.lf 17799115 19596754))) (.lf 27422593 30264301)))) (.spC (.spC (.spT (.spC (.spT (.lf 16216547 16216547) (.lf 17755913 19550111)) (.spT (.lf 16183318 16183318) (.lf 17721097 19515296))) (.lf 27356032 30174358)) (.spT (.spC (.spT (.lf 16150332 16150332) (.lf 17694058 19484540)) (.spT (.lf 16117584 16117584) (.lf 17668139 19441342))) (.lf 27289343 30084349))) (.spC (.spT (.spC (.spT (.lf 16085074 16085074) (.lf 17657339 19416709)) (.spT (.lf 16052798 16052798) (.lf 17614482 19373851))) (.spC (.lf 27384990 30090656) (.lf 27304761 30063913))) (.spT (.spC (.spT (.lf 16020755 16020755) (.lf 17580112 19335660)) (.spT (.lf 15988941 15988941) (.lf 17554448 19309995))) (.spC (.spT (.lf 26286609 26286609) (.lf 27278174 30041135)) (.lf 27251483 29987753))))))) = true) :=
  ⟨c4_B2a_sub_86, c4_B2a_sub_87, c4_B2a_sub_88, c4_B2a_sub_89, c4_B2a_bot_s1_1, c4_B2a_sub_91⟩
