-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P05_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:46:08.833118+00:00
-- url     : https://prove2.me/submissions/ec2b491a-e6df-4b85-b1d9-54e1ac57f94b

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

private theorem c4_B1b_sub_92_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 216721881 216721881) (.lf 225951560 251713994)) (.spT (.lf 212974128 212974128) (.lf 222455211 247343558))) (.spC (.lf 306642764 345872617) (.lf 306642764 345872617))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_92_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 209726976 209726976) (.lf 219435694 243017690)) (.spT (.lf 206904560 206904560) (.lf 216668803 239612286))) (.spC (.lf 298666508 335152776) (.lf 298666508 335152776))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_92_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 204445709 204445709) (.lf 214053039 236323597)) (.spT (.lf 202300557 202300557) (.lf 211780275 234257448))) (.spC (.lf 292149610 326040808) (.lf 292149610 326040808))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_92_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 200428048 200428048) (.lf 209733044 232283453)) (.spT (.lf 198794072 198794072) (.lf 207792018 230546745))) (.spC (.lf 286711969 320477199) (.lf 286711969 320477199))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_92_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 197370064 197370064) (.lf 206107603 229032014)) (.spT (.lf 196131918 196131918) (.lf 204400916 227325326))) (.lf 281755872 315701244)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_92_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 195059157 195059157) (.lf 203037251 226300195)) (.spT (.lf 194134274 194134274) (.lf 202245683 225211789))) (.lf 278338164 312687195)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_92_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 193342216 193342216) (.lf 201589722 224180502)) (.spT (.lf 192669974 192669974) (.lf 201099474 223101958))) (.lf 276457565 310059985)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_92_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 192106246 192106246) (.lf 200755786 222300366)) (.spT (.lf 191641170 191641170) (.lf 200363302 221613518))) (.lf 276309039 308723257)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_92 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 216721881 216721881) (.lf 225951560 251713994)) (.spT (.lf 212974128 212974128) (.lf 222455211 247343558))) (.spC (.lf 306642764 345872617) (.lf 306642764 345872617))) (.spT (.spC (.spT (.lf 209726976 209726976) (.lf 219435694 243017690)) (.spT (.lf 206904560 206904560) (.lf 216668803 239612286))) (.spC (.lf 298666508 335152776) (.lf 298666508 335152776)))) (.spC (.spT (.spC (.spT (.lf 204445709 204445709) (.lf 214053039 236323597)) (.spT (.lf 202300557 202300557) (.lf 211780275 234257448))) (.spC (.lf 292149610 326040808) (.lf 292149610 326040808))) (.spT (.spC (.spT (.lf 200428048 200428048) (.lf 209733044 232283453)) (.spT (.lf 198794072 198794072) (.lf 207792018 230546745))) (.spC (.lf 286711969 320477199) (.lf 286711969 320477199))))) (.spC (.spC (.spT (.spC (.spT (.lf 197370064 197370064) (.lf 206107603 229032014)) (.spT (.lf 196131918 196131918) (.lf 204400916 227325326))) (.lf 281755872 315701244)) (.spT (.spC (.spT (.lf 195059157 195059157) (.lf 203037251 226300195)) (.spT (.lf 194134274 194134274) (.lf 202245683 225211789))) (.lf 278338164 312687195))) (.spC (.spT (.spC (.spT (.lf 193342216 193342216) (.lf 201589722 224180502)) (.spT (.lf 192669974 192669974) (.lf 201099474 223101958))) (.lf 276457565 310059985)) (.spT (.spC (.spT (.lf 192106246 192106246) (.lf 200755786 222300366)) (.spT (.lf 191641170 191641170) (.lf 200363302 221613518))) (.lf 276309039 308723257))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B1b_sub_92_p0 c4_B1b_sub_92_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B1b_sub_92_p2 c4_B1b_sub_92_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B1b_sub_92_p4 c4_B1b_sub_92_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B1b_sub_92_p6 c4_B1b_sub_92_p7)))

private theorem c4_B1b_sub_93_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 386537623 443221808) (.lf 426524273 492372066)) (.spT (.lf 376836871 429622744) (.lf 415819996 476727353))) (.spC (.lf 575774223 681267486) (.lf 575774223 681267486))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_93_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 370348818 418638583) (.lf 408660764 464932185)) (.spT (.lf 364179276 409807717) (.lf 402720928 455428447))) (.spC (.lf 555675389 646031206) (.lf 555675389 646031206))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_93_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 359373439 405389795) (.lf 396550002 448762452)) (.spT (.lf 354408872 400890538) (.lf 391916506 445287330))) (.spC (.lf 543663488 625407322) (.lf 543663488 625407322))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_93_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 351610568 398419235) (.lf 387984075 442370556)) (.spT (.lf 349826901 395522530) (.lf 386849619 439345339))) (.spC (.lf 533673540 618749127) (.lf 533673540 618749127))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_93 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 386537623 443221808) (.lf 426524273 492372066)) (.spT (.lf 376836871 429622744) (.lf 415819996 476727353))) (.spC (.lf 575774223 681267486) (.lf 575774223 681267486))) (.spT (.spC (.spT (.lf 370348818 418638583) (.lf 408660764 464932185)) (.spT (.lf 364179276 409807717) (.lf 402720928 455428447))) (.spC (.lf 555675389 646031206) (.lf 555675389 646031206)))) (.spC (.spT (.spC (.spT (.lf 359373439 405389795) (.lf 396550002 448762452)) (.spT (.lf 354408872 400890538) (.lf 391916506 445287330))) (.spC (.lf 543663488 625407322) (.lf 543663488 625407322))) (.spT (.spC (.spT (.lf 351610568 398419235) (.lf 387984075 442370556)) (.spT (.lf 349826901 395522530) (.lf 386849619 439345339))) (.spC (.lf 533673540 618749127) (.lf 533673540 618749127))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B1b_sub_93_p0 c4_B1b_sub_93_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B1b_sub_93_p2 c4_B1b_sub_93_p3))

private theorem c4_B1b_sub_94_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 727621917 881633711) (.lf 727621917 881633711)) (.lf 871272595 1087741207)) (.spT (.lf 700964851 835258478) (.lf 772645863 931084674))) (.spC (.lf 1062372623 1356963920) (.spT (.lf 978369710 1222643553) (.lf 1045773051 1322727302)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_94_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 688552782 807447257) (.lf 758148440 899254295)) (.spT (.lf 677481887 797044999) (.lf 746761520 883826856))) (.spC (.lf 1023924852 1258139520) (.lf 1023924852 1258139520))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_94 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 727621917 881633711) (.lf 727621917 881633711)) (.lf 871272595 1087741207)) (.spT (.lf 700964851 835258478) (.lf 772645863 931084674))) (.spC (.lf 1062372623 1356963920) (.spT (.lf 978369710 1222643553) (.lf 1045773051 1322727302)))) (.spT (.spC (.spT (.lf 688552782 807447257) (.lf 758148440 899254295)) (.spT (.lf 677481887 797044999) (.lf 746761520 883826856))) (.spC (.lf 1023924852 1258139520) (.lf 1023924852 1258139520)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B1b_sub_94_p0 c4_B1b_sub_94_p1)

private theorem c4_B1b_sub_95_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.spC (.lf 1319849780 1776612904) (.lf 1319849780 1776612904)) (.spC (.lf 1556745895 2205282064) (.lf 1556745895 2205282064))) (.spT (.spC (.lf 1279549024 1639693667) (.lf 1279549024 1639693667)) (.lf 1520147985 2022464742))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_95_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.spC (.lf 1785008230 2654562402) (.lf 1785008230 2654562402)) (.spC (.lf 2038860379 3269605597) (.lf 1999801751 3121182811))) (.spT (.lf 1737474982 2403515912) (.lf 1945684794 2805576238))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_95 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1319849780 1776612904) (.lf 1319849780 1776612904)) (.spC (.lf 1556745895 2205282064) (.lf 1556745895 2205282064))) (.spT (.spC (.lf 1279549024 1639693667) (.lf 1279549024 1639693667)) (.lf 1520147985 2022464742))) (.spC (.spT (.spC (.lf 1785008230 2654562402) (.lf 1785008230 2654562402)) (.spC (.lf 2038860379 3269605597) (.lf 1999801751 3121182811))) (.spT (.lf 1737474982 2403515912) (.lf 1945684794 2805576238)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B1b_sub_95_p0 c4_B1b_sub_95_p1)

theorem c4_B1b_bot_s1_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B1b_sub_97_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16863338 16863338) (.lf 21932252 21932252)) (.spT (.lf 16824013 16824013) (.lf 21892339 21892339))) (.spC (.spT (.lf 27001165 27001165) (.lf 28298422 30554578)) (.spT (.lf 26960664 26960664) (.lf 28270733 30526889)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_97_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16784996 16784996) (.lf 21852765 21852765)) (.spT (.lf 16746283 16746283) (.lf 21813528 21813528))) (.spC (.spT (.lf 26920535 26920535) (.lf 28229402 30461754)) (.spT (.lf 26880772 26880772) (.lf 28201780 30434132)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_97_p2 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16707871 16707871) (.lf 21774622 21774622)) (.spT (.lf 16669758 16669758) (.lf 21736045 21736045))) (.spC (.spT (.lf 26841373 26841373) (.lf 28146859 30377805)) (.spT (.lf 26802333 26802333) (.lf 28105568 30336514)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_97_p3 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16631938 16631938) (.lf 21697793 21697793)) (.spT (.lf 16594411 16594411) (.lf 21659863 21659863))) (.spC (.spT (.lf 26763648 26763648) (.lf 28078202 30299016)) (.spT (.lf 26725315 26725315) (.lf 28050755 30257846)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_97_p4 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16557171 16557171) (.lf 21622250 21622250)) (.spT (.lf 16520217 16520217) (.lf 21584952 21584952))) (.spC (.spT (.lf 26687329 26687329) (.lf 28009895 30218345)) (.spT (.lf 26649687 26649687) (.lf 27982528 30177295)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_97_p5 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16483544 16483544) (.lf 21547965 21547965)) (.spT (.lf 16447151 16447151) (.lf 21511286 21511286))) (.spC (.spT (.lf 26612385 26612385) (.lf 27941611 30124147)) (.spT (.lf 26575420 26575420) (.lf 27900661 30083197)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_97_p6 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16411034 16411034) (.lf 21474911 21474911)) (.spT (.lf 16375190 16375190) (.lf 21438837 21438837))) (.spC (.spT (.lf 26538788 26538788) (.lf 27873587 30045914)) (.spT (.lf 26502485 26502485) (.lf 27846380 30005103)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_97_p7 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16339616 16339616) (.lf 21403062 21403062)) (.spT (.lf 16304310 16304310) (.lf 21367582 21367582))) (.spC (.spT (.lf 26466508 26466508) (.lf 27805602 29965730)) (.spT (.lf 26430854 26430854) (.lf 27778462 29925019)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_97 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16863338 16863338) (.lf 21932252 21932252)) (.spT (.lf 16824013 16824013) (.lf 21892339 21892339))) (.spC (.spT (.lf 27001165 27001165) (.lf 28298422 30554578)) (.spT (.lf 26960664 26960664) (.lf 28270733 30526889)))) (.spT (.spC (.spT (.lf 16784996 16784996) (.lf 21852765 21852765)) (.spT (.lf 16746283 16746283) (.lf 21813528 21813528))) (.spC (.spT (.lf 26920535 26920535) (.lf 28229402 30461754)) (.spT (.lf 26880772 26880772) (.lf 28201780 30434132))))) (.spC (.spT (.spC (.spT (.lf 16707871 16707871) (.lf 21774622 21774622)) (.spT (.lf 16669758 16669758) (.lf 21736045 21736045))) (.spC (.spT (.lf 26841373 26841373) (.lf 28146859 30377805)) (.spT (.lf 26802333 26802333) (.lf 28105568 30336514)))) (.spT (.spC (.spT (.lf 16631938 16631938) (.lf 21697793 21697793)) (.spT (.lf 16594411 16594411) (.lf 21659863 21659863))) (.spC (.spT (.lf 26763648 26763648) (.lf 28078202 30299016)) (.spT (.lf 26725315 26725315) (.lf 28050755 30257846)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16557171 16557171) (.lf 21622250 21622250)) (.spT (.lf 16520217 16520217) (.lf 21584952 21584952))) (.spC (.spT (.lf 26687329 26687329) (.lf 28009895 30218345)) (.spT (.lf 26649687 26649687) (.lf 27982528 30177295)))) (.spT (.spC (.spT (.lf 16483544 16483544) (.lf 21547965 21547965)) (.spT (.lf 16447151 16447151) (.lf 21511286 21511286))) (.spC (.spT (.lf 26612385 26612385) (.lf 27941611 30124147)) (.spT (.lf 26575420 26575420) (.lf 27900661 30083197))))) (.spC (.spT (.spC (.spT (.lf 16411034 16411034) (.lf 21474911 21474911)) (.spT (.lf 16375190 16375190) (.lf 21438837 21438837))) (.spC (.spT (.lf 26538788 26538788) (.lf 27873587 30045914)) (.spT (.lf 26502485 26502485) (.lf 27846380 30005103)))) (.spT (.spC (.spT (.lf 16339616 16339616) (.lf 21403062 21403062)) (.spT (.lf 16304310 16304310) (.lf 21367582 21367582))) (.spC (.spT (.lf 26466508 26466508) (.lf 27805602 29965730)) (.spT (.lf 26430854 26430854) (.lf 27778462 29925019))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩) (by decide +kernel) c4_B1b_sub_97_p0 c4_B1b_sub_97_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩) (by decide +kernel) c4_B1b_sub_97_p2 c4_B1b_sub_97_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) c4_B1b_sub_97_p4 c4_B1b_sub_97_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) c4_B1b_sub_97_p6 c4_B1b_sub_97_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 216721881 216721881) (.lf 225951560 251713994)) (.spT (.lf 212974128 212974128) (.lf 222455211 247343558))) (.spC (.lf 306642764 345872617) (.lf 306642764 345872617))) (.spT (.spC (.spT (.lf 209726976 209726976) (.lf 219435694 243017690)) (.spT (.lf 206904560 206904560) (.lf 216668803 239612286))) (.spC (.lf 298666508 335152776) (.lf 298666508 335152776)))) (.spC (.spT (.spC (.spT (.lf 204445709 204445709) (.lf 214053039 236323597)) (.spT (.lf 202300557 202300557) (.lf 211780275 234257448))) (.spC (.lf 292149610 326040808) (.lf 292149610 326040808))) (.spT (.spC (.spT (.lf 200428048 200428048) (.lf 209733044 232283453)) (.spT (.lf 198794072 198794072) (.lf 207792018 230546745))) (.spC (.lf 286711969 320477199) (.lf 286711969 320477199))))) (.spC (.spC (.spT (.spC (.spT (.lf 197370064 197370064) (.lf 206107603 229032014)) (.spT (.lf 196131918 196131918) (.lf 204400916 227325326))) (.lf 281755872 315701244)) (.spT (.spC (.spT (.lf 195059157 195059157) (.lf 203037251 226300195)) (.spT (.lf 194134274 194134274) (.lf 202245683 225211789))) (.lf 278338164 312687195))) (.spC (.spT (.spC (.spT (.lf 193342216 193342216) (.lf 201589722 224180502)) (.spT (.lf 192669974 192669974) (.lf 201099474 223101958))) (.lf 276457565 310059985)) (.spT (.spC (.spT (.lf 192106246 192106246) (.lf 200755786 222300366)) (.spT (.lf 191641170 191641170) (.lf 200363302 221613518))) (.lf 276309039 308723257))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 386537623 443221808) (.lf 426524273 492372066)) (.spT (.lf 376836871 429622744) (.lf 415819996 476727353))) (.spC (.lf 575774223 681267486) (.lf 575774223 681267486))) (.spT (.spC (.spT (.lf 370348818 418638583) (.lf 408660764 464932185)) (.spT (.lf 364179276 409807717) (.lf 402720928 455428447))) (.spC (.lf 555675389 646031206) (.lf 555675389 646031206)))) (.spC (.spT (.spC (.spT (.lf 359373439 405389795) (.lf 396550002 448762452)) (.spT (.lf 354408872 400890538) (.lf 391916506 445287330))) (.spC (.lf 543663488 625407322) (.lf 543663488 625407322))) (.spT (.spC (.spT (.lf 351610568 398419235) (.lf 387984075 442370556)) (.spT (.lf 349826901 395522530) (.lf 386849619 439345339))) (.spC (.lf 533673540 618749127) (.lf 533673540 618749127))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 727621917 881633711) (.lf 727621917 881633711)) (.lf 871272595 1087741207)) (.spT (.lf 700964851 835258478) (.lf 772645863 931084674))) (.spC (.lf 1062372623 1356963920) (.spT (.lf 978369710 1222643553) (.lf 1045773051 1322727302)))) (.spT (.spC (.spT (.lf 688552782 807447257) (.lf 758148440 899254295)) (.spT (.lf 677481887 797044999) (.lf 746761520 883826856))) (.spC (.lf 1023924852 1258139520) (.lf 1023924852 1258139520)))) = true) ∧
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1319849780 1776612904) (.lf 1319849780 1776612904)) (.spC (.lf 1556745895 2205282064) (.lf 1556745895 2205282064))) (.spT (.spC (.lf 1279549024 1639693667) (.lf 1279549024 1639693667)) (.lf 1520147985 2022464742))) (.spC (.spT (.spC (.lf 1785008230 2654562402) (.lf 1785008230 2654562402)) (.spC (.lf 2038860379 3269605597) (.lf 1999801751 3121182811))) (.spT (.lf 1737474982 2403515912) (.lf 1945684794 2805576238)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16863338 16863338) (.lf 21932252 21932252)) (.spT (.lf 16824013 16824013) (.lf 21892339 21892339))) (.spC (.spT (.lf 27001165 27001165) (.lf 28298422 30554578)) (.spT (.lf 26960664 26960664) (.lf 28270733 30526889)))) (.spT (.spC (.spT (.lf 16784996 16784996) (.lf 21852765 21852765)) (.spT (.lf 16746283 16746283) (.lf 21813528 21813528))) (.spC (.spT (.lf 26920535 26920535) (.lf 28229402 30461754)) (.spT (.lf 26880772 26880772) (.lf 28201780 30434132))))) (.spC (.spT (.spC (.spT (.lf 16707871 16707871) (.lf 21774622 21774622)) (.spT (.lf 16669758 16669758) (.lf 21736045 21736045))) (.spC (.spT (.lf 26841373 26841373) (.lf 28146859 30377805)) (.spT (.lf 26802333 26802333) (.lf 28105568 30336514)))) (.spT (.spC (.spT (.lf 16631938 16631938) (.lf 21697793 21697793)) (.spT (.lf 16594411 16594411) (.lf 21659863 21659863))) (.spC (.spT (.lf 26763648 26763648) (.lf 28078202 30299016)) (.spT (.lf 26725315 26725315) (.lf 28050755 30257846)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16557171 16557171) (.lf 21622250 21622250)) (.spT (.lf 16520217 16520217) (.lf 21584952 21584952))) (.spC (.spT (.lf 26687329 26687329) (.lf 28009895 30218345)) (.spT (.lf 26649687 26649687) (.lf 27982528 30177295)))) (.spT (.spC (.spT (.lf 16483544 16483544) (.lf 21547965 21547965)) (.spT (.lf 16447151 16447151) (.lf 21511286 21511286))) (.spC (.spT (.lf 26612385 26612385) (.lf 27941611 30124147)) (.spT (.lf 26575420 26575420) (.lf 27900661 30083197))))) (.spC (.spT (.spC (.spT (.lf 16411034 16411034) (.lf 21474911 21474911)) (.spT (.lf 16375190 16375190) (.lf 21438837 21438837))) (.spC (.spT (.lf 26538788 26538788) (.lf 27873587 30045914)) (.spT (.lf 26502485 26502485) (.lf 27846380 30005103)))) (.spT (.spC (.spT (.lf 16339616 16339616) (.lf 21403062 21403062)) (.spT (.lf 16304310 16304310) (.lf 21367582 21367582))) (.spC (.spT (.lf 26466508 26466508) (.lf 27805602 29965730)) (.spT (.lf 26430854 26430854) (.lf 27778462 29925019))))))) = true) :=
  ⟨c4_B1b_sub_92, c4_B1b_sub_93, c4_B1b_sub_94, c4_B1b_sub_95, c4_B1b_bot_s1_1, c4_B1b_sub_97⟩
