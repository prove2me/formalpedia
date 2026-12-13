-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P00_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:18:57.034208+00:00
-- url     : https://prove2.me/submissions/d7d4b72e-abd1-4dfc-ab85-be38ec401035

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
import Definitions.hex_b9.hex_4d.Def_YuHalf_Cert_Data_C4_B12_Base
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

theorem c4_B12_bot_s0_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B12_sub_1_p0 :
    evalC4Tree fn4_B12_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 11047378 29609422) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_1_p1 :
    evalC4Tree fn4_B12_s0_0 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 10604545 28400315) (.spC (.lf 10397425 27861803) (.spC (.lf 10295888 27597806) (.spC (.spT (.lf 14582777 14582777) (.lf 10275700 27537242)) (.spT (.lf 14495798 14495798) (.lf 10225624 27417059)))))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_1_p2 :
    evalC4Tree fn4_B12_s0_0 ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14410365 14410365) (.lf 10178415 27293224)) (.spT (.lf 14326438 14326438) (.lf 10138733 27164258))) (.spC (.spT (.lf 14243977 14243977) (.lf 10099205 27055557)) (.spT (.lf 14162943 14162943) (.lf 10059832 26937438)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_1_p3 :
    evalC4Tree fn4_B12_s0_0 ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14083301 14083301) (.lf 10011071 26830463)) (.spT (.lf 14005014 14005014) (.lf 9972042 26723132))) (.spC (.spT (.lf 13928049 13928049) (.lf 9933098 26606452)) (.spT (.lf 13852372 13852372) (.lf 9884738 26500060)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_1_p4 :
    evalC4Tree fn4_B12_s0_0 ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13777951 13777951) (.lf 9846086 26394316)) (.spT (.lf 13704754 13704754) (.lf 9817268 26288651))) (.spC (.spT (.lf 13632753 13632753) (.lf 9778994 26202534)) (.spT (.lf 13561918 13561918) (.lf 9740869 26097691)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_1_p5 :
    evalC4Tree fn4_B12_s0_0 ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13492221 13492221) (.lf 9703131 25993676)) (.spT (.lf 13423635 13423635) (.lf 9665339 25899195))) (.spC (.spT (.lf 13356133 13356133) (.lf 9627602 25804807)) (.spT (.lf 6899586 18801901) (.lf 9599424 25701486)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_1_p6 :
    evalC4Tree fn4_B12_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 21304083 57231320) (.spC (.lf 20471892 54984405) (.spC (.lf 20152019 54104754) (.spC (.lf 19994581 53711160) (.lf 19994581 53711160))))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_1_p7 :
    evalC4Tree fn4_B12_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.lf 36670502 98840586) (.spC (.lf 35811037 96620301) (.spC (.lf 35531264 95711037) (.spC (.lf 35357771 95329353) (.lf 35357771 95329353))))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_1_p8 :
    evalC4Tree fn4_B12_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.lf 67317862 182595018) (.spC (.lf 66528981 180359855) (.spC (.lf 66204133 179515249) (.lf 66204133 179515249)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_1_p9 :
    evalC4Tree fn4_B12_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.lf 128151236 352087459) (.spC (.lf 127400350 350085096) (.lf 127400350 350085096))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_1_p10 :
    evalC4Tree fn4_B12_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.lf 248108414 697644448) (.lf 248108414 697644448)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_1_p11 :
    evalC4Tree fn4_B12_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 478416411 1402032277) (.lf 478416411 1402032277)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_1_p12 :
    evalC4Tree fn4_B12_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.lf 898887196 2755364425) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_1 :
    evalC4Tree fn4_B12_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 11047378 29609422) (.spC (.spC (.lf 10604545 28400315) (.spC (.lf 10397425 27861803) (.spC (.lf 10295888 27597806) (.spC (.spT (.lf 14582777 14582777) (.lf 10275700 27537242)) (.spT (.lf 14495798 14495798) (.lf 10225624 27417059)))))) (.spC (.spC (.spC (.spC (.spT (.lf 14410365 14410365) (.lf 10178415 27293224)) (.spT (.lf 14326438 14326438) (.lf 10138733 27164258))) (.spC (.spT (.lf 14243977 14243977) (.lf 10099205 27055557)) (.spT (.lf 14162943 14162943) (.lf 10059832 26937438)))) (.spC (.spC (.spT (.lf 14083301 14083301) (.lf 10011071 26830463)) (.spT (.lf 14005014 14005014) (.lf 9972042 26723132))) (.spC (.spT (.lf 13928049 13928049) (.lf 9933098 26606452)) (.spT (.lf 13852372 13852372) (.lf 9884738 26500060))))) (.spC (.spC (.spC (.spT (.lf 13777951 13777951) (.lf 9846086 26394316)) (.spT (.lf 13704754 13704754) (.lf 9817268 26288651))) (.spC (.spT (.lf 13632753 13632753) (.lf 9778994 26202534)) (.spT (.lf 13561918 13561918) (.lf 9740869 26097691)))) (.spC (.spC (.spT (.lf 13492221 13492221) (.lf 9703131 25993676)) (.spT (.lf 13423635 13423635) (.lf 9665339 25899195))) (.spC (.spT (.lf 13356133 13356133) (.lf 9627602 25804807)) (.spT (.lf 6899586 18801901) (.lf 9599424 25701486)))))))) (.spC (.lf 21304083 57231320) (.spC (.lf 20471892 54984405) (.spC (.lf 20152019 54104754) (.spC (.lf 19994581 53711160) (.lf 19994581 53711160)))))) (.spC (.lf 36670502 98840586) (.spC (.lf 35811037 96620301) (.spC (.lf 35531264 95711037) (.spC (.lf 35357771 95329353) (.lf 35357771 95329353)))))) (.spC (.lf 67317862 182595018) (.spC (.lf 66528981 180359855) (.spC (.lf 66204133 179515249) (.lf 66204133 179515249))))) (.spC (.lf 128151236 352087459) (.spC (.lf 127400350 350085096) (.lf 127400350 350085096)))) (.spC (.lf 248108414 697644448) (.lf 248108414 697644448))) (.spC (.lf 478416411 1402032277) (.lf 478416411 1402032277))) (.lf 898887196 2755364425)) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩) (by decide +kernel) c4_B12_sub_1_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩) (by decide +kernel) c4_B12_sub_1_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩) (by decide +kernel) c4_B12_sub_1_p2 c4_B12_sub_1_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩) (by decide +kernel) c4_B12_sub_1_p4 c4_B12_sub_1_p5)))) c4_B12_sub_1_p6) c4_B12_sub_1_p7) c4_B12_sub_1_p8) c4_B12_sub_1_p9) c4_B12_sub_1_p10) c4_B12_sub_1_p11) c4_B12_sub_1_p12)

theorem c4_B12_bot_s0_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B12_sub_3_p0 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.lf 13856970 37105909) (.lf 13856970 37105909)) (.spC (.lf 13642133 36353980) (.lf 13642133 36353980))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_3_p1 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.lf 13404823 35642565) (.spT (.lf 10755092 28593865) (.lf 13365551 35485478))) (.spC (.spT (.lf 10671433 28309905) (.lf 13261587 35147911)) (.spT (.lf 10485587 28040610) (.lf 13158384 34825402)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_3_p2 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10405325 27573906) (.lf 13057663 34510790)) (.spT (.lf 10334472 27316294) (.lf 12968749 34205942))) (.spC (.spT (.lf 10254135 27067369) (.lf 12867934 33903459)) (.spT (.lf 10194169 26831426) (.lf 12792683 33627538)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_3_p3 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10115172 26610707) (.lf 12693549 33354155)) (.spT (.lf 10056134 26181235) (.lf 12619462 33082503))) (.spC (.spT (.lf 9997096 25950772) (.lf 12545375 32811524)) (.spT (.lf 9919298 25760089) (.lf 12447746 32567450)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_3_p4 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9868548 25535597) (.lf 12384061 32308130)) (.spT (.lf 9714764 25238004) (.lf 12311780 32067195))) (.spC (.spT (.lf 9657832 25049759) (.lf 12239629 31838928)) (.spT (.lf 9592004 24774624) (.lf 12156204 31612489)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_3_p5 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9450879 24582158) (.lf 12097125 31386791)) (.spT (.lf 9395611 24397930) (.lf 12026382 31162770))) (.spC (.spT (.lf 9349876 24126504) (.lf 11967841 30951913)) (.spT (.lf 9304356 24043019) (.lf 11909575 30742155)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_3_p6 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9250915 23703112) (.lf 11841171 30548789)) (.spT (.lf 9205832 23540274) (.lf 11783465 30352590))) (.spC (.spT (.lf 9160960 23378357) (.lf 11726029 30157467)) (.spT (.lf 9111947 23226417) (.lf 11663292 29969258)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_3_p7 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8886208 22890614) (.lf 11606475 29781959)) (.spT (.lf 8847214 22739768) (.lf 11555545 29600873))) (.spC (.spT (.lf 8804224 22604548) (.lf 11499395 29432314)) (.spT (.lf 8761319 22458494) (.lf 11443355 29252986)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_3 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 13856970 37105909) (.lf 13856970 37105909)) (.spC (.lf 13642133 36353980) (.lf 13642133 36353980))) (.spC (.spC (.lf 13404823 35642565) (.spT (.lf 10755092 28593865) (.lf 13365551 35485478))) (.spC (.spT (.lf 10671433 28309905) (.lf 13261587 35147911)) (.spT (.lf 10485587 28040610) (.lf 13158384 34825402))))) (.spC (.spC (.spC (.spT (.lf 10405325 27573906) (.lf 13057663 34510790)) (.spT (.lf 10334472 27316294) (.lf 12968749 34205942))) (.spC (.spT (.lf 10254135 27067369) (.lf 12867934 33903459)) (.spT (.lf 10194169 26831426) (.lf 12792683 33627538)))) (.spC (.spC (.spT (.lf 10115172 26610707) (.lf 12693549 33354155)) (.spT (.lf 10056134 26181235) (.lf 12619462 33082503))) (.spC (.spT (.lf 9997096 25950772) (.lf 12545375 32811524)) (.spT (.lf 9919298 25760089) (.lf 12447746 32567450)))))) (.spC (.spC (.spC (.spC (.spT (.lf 9868548 25535597) (.lf 12384061 32308130)) (.spT (.lf 9714764 25238004) (.lf 12311780 32067195))) (.spC (.spT (.lf 9657832 25049759) (.lf 12239629 31838928)) (.spT (.lf 9592004 24774624) (.lf 12156204 31612489)))) (.spC (.spC (.spT (.lf 9450879 24582158) (.lf 12097125 31386791)) (.spT (.lf 9395611 24397930) (.lf 12026382 31162770))) (.spC (.spT (.lf 9349876 24126504) (.lf 11967841 30951913)) (.spT (.lf 9304356 24043019) (.lf 11909575 30742155))))) (.spC (.spC (.spC (.spT (.lf 9250915 23703112) (.lf 11841171 30548789)) (.spT (.lf 9205832 23540274) (.lf 11783465 30352590))) (.spC (.spT (.lf 9160960 23378357) (.lf 11726029 30157467)) (.spT (.lf 9111947 23226417) (.lf 11663292 29969258)))) (.spC (.spC (.spT (.lf 8886208 22890614) (.lf 11606475 29781959)) (.spT (.lf 8847214 22739768) (.lf 11555545 29600873))) (.spC (.spT (.lf 8804224 22604548) (.lf 11499395 29432314)) (.spT (.lf 8761319 22458494) (.lf 11443355 29252986))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) c4_B12_sub_3_p0 c4_B12_sub_3_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩) (by decide +kernel) c4_B12_sub_3_p2 c4_B12_sub_3_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) c4_B12_sub_3_p4 c4_B12_sub_3_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) c4_B12_sub_3_p6 c4_B12_sub_3_p7)))

private theorem c4_B12_sub_4_p0 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8729194 22323058) (.lf 11401397 29092637)) (.spT (.lf 8686696 22189491) (.lf 11345888 28926112))) (.spC (.spT (.lf 8648613 22053148) (.lf 11296147 28760235)) (.spT (.lf 8610662 21752638) (.lf 11246578 28606022)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_4_p1 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8577235 21713888) (.lf 11202920 28453145)) (.spT (.lf 8543829 21500237) (.lf 11159286 28300427))) (.spC (.spT (.lf 8510487 21385475) (.lf 11115738 28159127)) (.spT (.lf 8477340 21271152) (.lf 11072444 28018422)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_4_p2 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8358395 21061102) (.lf 11029635 27868455)) (.spT (.lf 8325809 20958640) (.lf 10986634 27739453))) (.spC (.spT (.lf 8293349 20845910) (.lf 10943801 27600287)) (.spT (.lf 8175851 20648413) (.lf 10901135 27461623)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_4_p3 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8151874 20540608) (.lf 10869165 27333836)) (.spT (.lf 8120093 20439968) (.lf 10826790 27206711))) (.spC (.spT (.lf 8096365 20343725) (.lf 10795153 27090696)) (.spT (.lf 8064800 20159761) (.lf 10753067 26964437)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_4_p4 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8042642 20059679) (.lf 10723522 26845658)) (.spT (.lf 8011287 19877263) (.lf 10681715 26720237))) (.spC (.spT (.lf 7987907 19782853) (.lf 10650543 26605857)) (.spT (.lf 7964528 19688524) (.lf 10619371 26491559)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_4_p5 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 7933476 19601232) (.lf 10577968 26377743)) (.spT (.lf 7910279 19517947) (.lf 10547039 26274644))) (.spC (.spT (.lf 7722768 19424513) (.lf 10516109 26161395)) (.spT (.lf 7700186 19177882) (.lf 10485360 26058899)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_4_p6 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 7677715 19105626) (.lf 10454761 25966563)) (.spT (.lf 7655266 19013599) (.lf 10424192 25854475))) (.spC (.spT (.lf 7632904 18932199) (.lf 10393741 25753092)) (.spT (.lf 7610585 18850840) (.lf 10363350 25651788)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_4_p7 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 7595735 18773133) (.lf 10343129 25560811)) (.spT (.lf 7412365 18702182) (.lf 10312856 25469993))) (.spC (.spT (.lf 7390649 18621219) (.lf 10282642 25369203)) (.spT (.lf 7369018 18540650) (.lf 10252547 25268884)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_4 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 8729194 22323058) (.lf 11401397 29092637)) (.spT (.lf 8686696 22189491) (.lf 11345888 28926112))) (.spC (.spT (.lf 8648613 22053148) (.lf 11296147 28760235)) (.spT (.lf 8610662 21752638) (.lf 11246578 28606022)))) (.spC (.spC (.spT (.lf 8577235 21713888) (.lf 11202920 28453145)) (.spT (.lf 8543829 21500237) (.lf 11159286 28300427))) (.spC (.spT (.lf 8510487 21385475) (.lf 11115738 28159127)) (.spT (.lf 8477340 21271152) (.lf 11072444 28018422))))) (.spC (.spC (.spC (.spT (.lf 8358395 21061102) (.lf 11029635 27868455)) (.spT (.lf 8325809 20958640) (.lf 10986634 27739453))) (.spC (.spT (.lf 8293349 20845910) (.lf 10943801 27600287)) (.spT (.lf 8175851 20648413) (.lf 10901135 27461623)))) (.spC (.spC (.spT (.lf 8151874 20540608) (.lf 10869165 27333836)) (.spT (.lf 8120093 20439968) (.lf 10826790 27206711))) (.spC (.spT (.lf 8096365 20343725) (.lf 10795153 27090696)) (.spT (.lf 8064800 20159761) (.lf 10753067 26964437)))))) (.spC (.spC (.spC (.spC (.spT (.lf 8042642 20059679) (.lf 10723522 26845658)) (.spT (.lf 8011287 19877263) (.lf 10681715 26720237))) (.spC (.spT (.lf 7987907 19782853) (.lf 10650543 26605857)) (.spT (.lf 7964528 19688524) (.lf 10619371 26491559)))) (.spC (.spC (.spT (.lf 7933476 19601232) (.lf 10577968 26377743)) (.spT (.lf 7910279 19517947) (.lf 10547039 26274644))) (.spC (.spT (.lf 7722768 19424513) (.lf 10516109 26161395)) (.spT (.lf 7700186 19177882) (.lf 10485360 26058899))))) (.spC (.spC (.spC (.spT (.lf 7677715 19105626) (.lf 10454761 25966563)) (.spT (.lf 7655266 19013599) (.lf 10424192 25854475))) (.spC (.spT (.lf 7632904 18932199) (.lf 10393741 25753092)) (.spT (.lf 7610585 18850840) (.lf 10363350 25651788)))) (.spC (.spC (.spT (.lf 7595735 18773133) (.lf 10343129 25560811)) (.spT (.lf 7412365 18702182) (.lf 10312856 25469993))) (.spC (.spT (.lf 7390649 18621219) (.lf 10282642 25369203)) (.spT (.lf 7369018 18540650) (.lf 10252547 25268884))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) c4_B12_sub_4_p0 c4_B12_sub_4_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) c4_B12_sub_4_p2 c4_B12_sub_4_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) c4_B12_sub_4_p4 c4_B12_sub_4_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) c4_B12_sub_4_p6 c4_B12_sub_4_p7)))

private theorem c4_B12_sub_5_p0 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 23805920 63512454) (.lf 23805920 63512454)) (.spC (.lf 23073430 60880069) (.lf 23073430 60880069))) (.spC (.spC (.lf 22632335 58842745) (.lf 22632335 58842745)) (.spC (.lf 22195417 57095074) (.lf 22195417 57095074)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_5_p1 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 21861648 55718680) (.lf 21861648 55718680)) (.spC (.lf 21648986 54570305) (.lf 21648986 54570305))) (.spC (.spC (.lf 21439608 53607004) (.lf 21439608 53607004)) (.spC (.lf 21314474 52814490) (.lf 21314474 52814490)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_5 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 23805920 63512454) (.lf 23805920 63512454)) (.spC (.lf 23073430 60880069) (.lf 23073430 60880069))) (.spC (.spC (.lf 22632335 58842745) (.lf 22632335 58842745)) (.spC (.lf 22195417 57095074) (.lf 22195417 57095074)))) (.spC (.spC (.spC (.lf 21861648 55718680) (.lf 21861648 55718680)) (.spC (.lf 21648986 54570305) (.lf 21648986 54570305))) (.spC (.spC (.lf 21439608 53607004) (.lf 21439608 53607004)) (.spC (.lf 21314474 52814490) (.lf 21314474 52814490))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B12_sub_5_p0 c4_B12_sub_5_p1)

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B12_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 11047378 29609422) (.spC (.spC (.lf 10604545 28400315) (.spC (.lf 10397425 27861803) (.spC (.lf 10295888 27597806) (.spC (.spT (.lf 14582777 14582777) (.lf 10275700 27537242)) (.spT (.lf 14495798 14495798) (.lf 10225624 27417059)))))) (.spC (.spC (.spC (.spC (.spT (.lf 14410365 14410365) (.lf 10178415 27293224)) (.spT (.lf 14326438 14326438) (.lf 10138733 27164258))) (.spC (.spT (.lf 14243977 14243977) (.lf 10099205 27055557)) (.spT (.lf 14162943 14162943) (.lf 10059832 26937438)))) (.spC (.spC (.spT (.lf 14083301 14083301) (.lf 10011071 26830463)) (.spT (.lf 14005014 14005014) (.lf 9972042 26723132))) (.spC (.spT (.lf 13928049 13928049) (.lf 9933098 26606452)) (.spT (.lf 13852372 13852372) (.lf 9884738 26500060))))) (.spC (.spC (.spC (.spT (.lf 13777951 13777951) (.lf 9846086 26394316)) (.spT (.lf 13704754 13704754) (.lf 9817268 26288651))) (.spC (.spT (.lf 13632753 13632753) (.lf 9778994 26202534)) (.spT (.lf 13561918 13561918) (.lf 9740869 26097691)))) (.spC (.spC (.spT (.lf 13492221 13492221) (.lf 9703131 25993676)) (.spT (.lf 13423635 13423635) (.lf 9665339 25899195))) (.spC (.spT (.lf 13356133 13356133) (.lf 9627602 25804807)) (.spT (.lf 6899586 18801901) (.lf 9599424 25701486)))))))) (.spC (.lf 21304083 57231320) (.spC (.lf 20471892 54984405) (.spC (.lf 20152019 54104754) (.spC (.lf 19994581 53711160) (.lf 19994581 53711160)))))) (.spC (.lf 36670502 98840586) (.spC (.lf 35811037 96620301) (.spC (.lf 35531264 95711037) (.spC (.lf 35357771 95329353) (.lf 35357771 95329353)))))) (.spC (.lf 67317862 182595018) (.spC (.lf 66528981 180359855) (.spC (.lf 66204133 179515249) (.lf 66204133 179515249))))) (.spC (.lf 128151236 352087459) (.spC (.lf 127400350 350085096) (.lf 127400350 350085096)))) (.spC (.lf 248108414 697644448) (.lf 248108414 697644448))) (.spC (.lf 478416411 1402032277) (.lf 478416411 1402032277))) (.lf 898887196 2755364425)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 13856970 37105909) (.lf 13856970 37105909)) (.spC (.lf 13642133 36353980) (.lf 13642133 36353980))) (.spC (.spC (.lf 13404823 35642565) (.spT (.lf 10755092 28593865) (.lf 13365551 35485478))) (.spC (.spT (.lf 10671433 28309905) (.lf 13261587 35147911)) (.spT (.lf 10485587 28040610) (.lf 13158384 34825402))))) (.spC (.spC (.spC (.spT (.lf 10405325 27573906) (.lf 13057663 34510790)) (.spT (.lf 10334472 27316294) (.lf 12968749 34205942))) (.spC (.spT (.lf 10254135 27067369) (.lf 12867934 33903459)) (.spT (.lf 10194169 26831426) (.lf 12792683 33627538)))) (.spC (.spC (.spT (.lf 10115172 26610707) (.lf 12693549 33354155)) (.spT (.lf 10056134 26181235) (.lf 12619462 33082503))) (.spC (.spT (.lf 9997096 25950772) (.lf 12545375 32811524)) (.spT (.lf 9919298 25760089) (.lf 12447746 32567450)))))) (.spC (.spC (.spC (.spC (.spT (.lf 9868548 25535597) (.lf 12384061 32308130)) (.spT (.lf 9714764 25238004) (.lf 12311780 32067195))) (.spC (.spT (.lf 9657832 25049759) (.lf 12239629 31838928)) (.spT (.lf 9592004 24774624) (.lf 12156204 31612489)))) (.spC (.spC (.spT (.lf 9450879 24582158) (.lf 12097125 31386791)) (.spT (.lf 9395611 24397930) (.lf 12026382 31162770))) (.spC (.spT (.lf 9349876 24126504) (.lf 11967841 30951913)) (.spT (.lf 9304356 24043019) (.lf 11909575 30742155))))) (.spC (.spC (.spC (.spT (.lf 9250915 23703112) (.lf 11841171 30548789)) (.spT (.lf 9205832 23540274) (.lf 11783465 30352590))) (.spC (.spT (.lf 9160960 23378357) (.lf 11726029 30157467)) (.spT (.lf 9111947 23226417) (.lf 11663292 29969258)))) (.spC (.spC (.spT (.lf 8886208 22890614) (.lf 11606475 29781959)) (.spT (.lf 8847214 22739768) (.lf 11555545 29600873))) (.spC (.spT (.lf 8804224 22604548) (.lf 11499395 29432314)) (.spT (.lf 8761319 22458494) (.lf 11443355 29252986))))))) = true) ∧
    (evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 8729194 22323058) (.lf 11401397 29092637)) (.spT (.lf 8686696 22189491) (.lf 11345888 28926112))) (.spC (.spT (.lf 8648613 22053148) (.lf 11296147 28760235)) (.spT (.lf 8610662 21752638) (.lf 11246578 28606022)))) (.spC (.spC (.spT (.lf 8577235 21713888) (.lf 11202920 28453145)) (.spT (.lf 8543829 21500237) (.lf 11159286 28300427))) (.spC (.spT (.lf 8510487 21385475) (.lf 11115738 28159127)) (.spT (.lf 8477340 21271152) (.lf 11072444 28018422))))) (.spC (.spC (.spC (.spT (.lf 8358395 21061102) (.lf 11029635 27868455)) (.spT (.lf 8325809 20958640) (.lf 10986634 27739453))) (.spC (.spT (.lf 8293349 20845910) (.lf 10943801 27600287)) (.spT (.lf 8175851 20648413) (.lf 10901135 27461623)))) (.spC (.spC (.spT (.lf 8151874 20540608) (.lf 10869165 27333836)) (.spT (.lf 8120093 20439968) (.lf 10826790 27206711))) (.spC (.spT (.lf 8096365 20343725) (.lf 10795153 27090696)) (.spT (.lf 8064800 20159761) (.lf 10753067 26964437)))))) (.spC (.spC (.spC (.spC (.spT (.lf 8042642 20059679) (.lf 10723522 26845658)) (.spT (.lf 8011287 19877263) (.lf 10681715 26720237))) (.spC (.spT (.lf 7987907 19782853) (.lf 10650543 26605857)) (.spT (.lf 7964528 19688524) (.lf 10619371 26491559)))) (.spC (.spC (.spT (.lf 7933476 19601232) (.lf 10577968 26377743)) (.spT (.lf 7910279 19517947) (.lf 10547039 26274644))) (.spC (.spT (.lf 7722768 19424513) (.lf 10516109 26161395)) (.spT (.lf 7700186 19177882) (.lf 10485360 26058899))))) (.spC (.spC (.spC (.spT (.lf 7677715 19105626) (.lf 10454761 25966563)) (.spT (.lf 7655266 19013599) (.lf 10424192 25854475))) (.spC (.spT (.lf 7632904 18932199) (.lf 10393741 25753092)) (.spT (.lf 7610585 18850840) (.lf 10363350 25651788)))) (.spC (.spC (.spT (.lf 7595735 18773133) (.lf 10343129 25560811)) (.spT (.lf 7412365 18702182) (.lf 10312856 25469993))) (.spC (.spT (.lf 7390649 18621219) (.lf 10282642 25369203)) (.spT (.lf 7369018 18540650) (.lf 10252547 25268884))))))) = true) ∧
    (evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 23805920 63512454) (.lf 23805920 63512454)) (.spC (.lf 23073430 60880069) (.lf 23073430 60880069))) (.spC (.spC (.lf 22632335 58842745) (.lf 22632335 58842745)) (.spC (.lf 22195417 57095074) (.lf 22195417 57095074)))) (.spC (.spC (.spC (.lf 21861648 55718680) (.lf 21861648 55718680)) (.spC (.lf 21648986 54570305) (.lf 21648986 54570305))) (.spC (.spC (.lf 21439608 53607004) (.lf 21439608 53607004)) (.spC (.lf 21314474 52814490) (.lf 21314474 52814490))))) = true) :=
  ⟨c4_B12_bot_s0_0, c4_B12_sub_1, c4_B12_bot_s0_1, c4_B12_sub_3, c4_B12_sub_4, c4_B12_sub_5⟩
