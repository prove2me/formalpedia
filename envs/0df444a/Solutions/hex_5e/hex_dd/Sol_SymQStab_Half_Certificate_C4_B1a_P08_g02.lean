-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P08_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:18:11.41609+00:00
-- url     : https://prove2.me/submissions/4895c647-1565-4b51-9796-aed3346cf7c0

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

private theorem c4_B1a_sub_148_p0 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231264648101233005954299068416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14480885 14480885) (.lf 15677010 16072910)) (.spT (.lf 14471979 14471979) (.lf 15669356 16065255))) (.lf 21638223 21638223)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_148_p1 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231264648101233005954299068416, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14463114 14463114) (.lf 15661712 16056280)) (.spT (.lf 14454291 14454291) (.lf 15654061 16048629))) (.lf 21629285 21629285)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_148_p2 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27367660 27367660) (.lf 29774088 30556257)) (.spT (.lf 27365756 27365756) (.lf 29774088 30556257))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_148_p3 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231419390606143678488661458944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14445510 14445510) (.lf 15651311 16043152)) (.spT (.lf 14436770 14436770) (.lf 15643672 16035514))) (.lf 21620546 21620546)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_148_p4 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231419390606143678488661458944, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14428072 14428072) (.lf 15633251 16025128)) (.spT (.lf 14419415 14419415) (.lf 15625625 16017502))) (.lf 21612003 21612003)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_148_p5 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27364075 27364075) (.lf 29788633 30559019)) (.spT (.lf 27362615 27362615) (.lf 29788633 30559019))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_148_p6 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231574133111054351023023849472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14410799 14410799) (.lf 15617984 16007239)) (.spT (.lf 14402224 14402224) (.lf 15617984 15999620))) (.lf 21603655 21603655)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_148_p7 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231574133111054351023023849472, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14393689 14393689) (.lf 15610366 15992001)) (.spT (.lf 14385196 14385196) (.lf 15602747 15984383))) (.lf 21595501 21595501)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_148_p8 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27361374 27361374) (.lf 29788626 30550649)) (.spT (.lf 27360352 27360352) (.lf 29788626 30550649))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_148_p9 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231728875615965023557386240000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14376742 14376742) (.lf 15593370 15973674)) (.spT (.lf 14368329 14368329) (.lf 15585756 15966060))) (.lf 21587540 21587540)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_148_p10 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231728875615965023557386240000, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14359956 14359956) (.lf 15578157 15958531)) (.spT (.lf 14351623 14351623) (.lf 15570551 15950924))) (.lf 21579770 21579770)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_148_p11 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27359547 27359547) (.lf 29806638 30550626)) (.spT (.lf 27358958 27358958) (.lf 29806638 30550626))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_148 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14480885 14480885) (.lf 15677010 16072910)) (.spT (.lf 14471979 14471979) (.lf 15669356 16065255))) (.lf 21638223 21638223)) (.spT (.spC (.spT (.lf 14463114 14463114) (.lf 15661712 16056280)) (.spT (.lf 14454291 14454291) (.lf 15654061 16048629))) (.lf 21629285 21629285))) (.spC (.spT (.lf 27367660 27367660) (.lf 29774088 30556257)) (.spT (.lf 27365756 27365756) (.lf 29774088 30556257)))) (.spT (.spC (.spT (.spC (.spT (.lf 14445510 14445510) (.lf 15651311 16043152)) (.spT (.lf 14436770 14436770) (.lf 15643672 16035514))) (.lf 21620546 21620546)) (.spT (.spC (.spT (.lf 14428072 14428072) (.lf 15633251 16025128)) (.spT (.lf 14419415 14419415) (.lf 15625625 16017502))) (.lf 21612003 21612003))) (.spC (.spT (.lf 27364075 27364075) (.lf 29788633 30559019)) (.spT (.lf 27362615 27362615) (.lf 29788633 30559019))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14410799 14410799) (.lf 15617984 16007239)) (.spT (.lf 14402224 14402224) (.lf 15617984 15999620))) (.lf 21603655 21603655)) (.spT (.spC (.spT (.lf 14393689 14393689) (.lf 15610366 15992001)) (.spT (.lf 14385196 14385196) (.lf 15602747 15984383))) (.lf 21595501 21595501))) (.spC (.spT (.lf 27361374 27361374) (.lf 29788626 30550649)) (.spT (.lf 27360352 27360352) (.lf 29788626 30550649)))) (.spT (.spC (.spT (.spC (.spT (.lf 14376742 14376742) (.lf 15593370 15973674)) (.spT (.lf 14368329 14368329) (.lf 15585756 15966060))) (.lf 21587540 21587540)) (.spT (.spC (.spT (.lf 14359956 14359956) (.lf 15578157 15958531)) (.spT (.lf 14351623 14351623) (.lf 15570551 15950924))) (.lf 21579770 21579770))) (.spC (.spT (.lf 27359547 27359547) (.lf 29806638 30550626)) (.spT (.lf 27358958 27358958) (.lf 29806638 30550626)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231264648101233005954299068416, 0, true⟩) (by decide +kernel) c4_B1a_sub_148_p0 c4_B1a_sub_148_p1) c4_B1a_sub_148_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231419390606143678488661458944, 0, true⟩) (by decide +kernel) c4_B1a_sub_148_p3 c4_B1a_sub_148_p4) c4_B1a_sub_148_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231574133111054351023023849472, 0, true⟩) (by decide +kernel) c4_B1a_sub_148_p6 c4_B1a_sub_148_p7) c4_B1a_sub_148_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231728875615965023557386240000, 0, true⟩) (by decide +kernel) c4_B1a_sub_148_p9 c4_B1a_sub_148_p10) c4_B1a_sub_148_p11)))

private theorem c4_B1a_sub_149_p0 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231883618120875696091748630528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14343330 14343330) (.lf 15570619 15947200)) (.spT (.lf 14335077 14335077) (.lf 15555443 15932024))) (.lf 21572190 21572190)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_149_p1 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231883618120875696091748630528, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14326863 14326863) (.lf 15555458 15932103)) (.spT (.lf 14318688 14318688) (.lf 15540296 15916942))) (.lf 21564799 21564799)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_149_p2 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27358583 27358583) (.lf 29810016 30553383)) (.spT (.lf 27358421 27358421) (.lf 29824593 30553383))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_149_p3 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14310552 14310552) (.lf 15540296 15911326)) (.spT (.lf 14302456 14302456) (.lf 15532716 15903746))) (.lf 21557595 21557595)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_149_p4 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14294398 14294398) (.lf 15525150 15896250)) (.spT (.lf 14286380 14286380) (.lf 15517577 15888677))) (.lf 21550578 21550578)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_149_p5 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27358472 27358472) (.lf 29824593 30553383)) (.spT (.lf 27358734 27358734) (.lf 29824593 30553383))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_149_p6 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14278399 14278399) (.lf 15517573 15884474)) (.spT (.lf 14270458 14270458) (.lf 15510000 15876901))) (.lf 21543747 21543747)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_149_p7 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14262554 14262554) (.lf 15502434 15869398)) (.spT (.lf 14254689 14254689) (.lf 15494868 15861832))) (.lf 21537099 21537099)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_149_p8 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27359205 27359205) (.lf 29824586 30556181)) (.spT (.lf 27359885 27359885) (.lf 29824586 30556181))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_149_p9 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14246862 14246862) (.lf 15487306 15851270)) (.spT (.lf 14239073 14239073) (.lf 15479744 15843707))) (.lf 21530634 21530634)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_149_p10 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14231321 14231321) (.lf 15472182 15834745)) (.spT (.lf 14223607 14223607) (.lf 15472182 15827183))) (.lf 21524352 21524352)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_149_p11 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27360772 27360772) (.lf 29839170 30562831)) (.spT (.lf 27361866 27361866) (.lf 29868310 30577401))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_149 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14343330 14343330) (.lf 15570619 15947200)) (.spT (.lf 14335077 14335077) (.lf 15555443 15932024))) (.lf 21572190 21572190)) (.spT (.spC (.spT (.lf 14326863 14326863) (.lf 15555458 15932103)) (.spT (.lf 14318688 14318688) (.lf 15540296 15916942))) (.lf 21564799 21564799))) (.spC (.spT (.lf 27358583 27358583) (.lf 29810016 30553383)) (.spT (.lf 27358421 27358421) (.lf 29824593 30553383)))) (.spT (.spC (.spT (.spC (.spT (.lf 14310552 14310552) (.lf 15540296 15911326)) (.spT (.lf 14302456 14302456) (.lf 15532716 15903746))) (.lf 21557595 21557595)) (.spT (.spC (.spT (.lf 14294398 14294398) (.lf 15525150 15896250)) (.spT (.lf 14286380 14286380) (.lf 15517577 15888677))) (.lf 21550578 21550578))) (.spC (.spT (.lf 27358472 27358472) (.lf 29824593 30553383)) (.spT (.lf 27358734 27358734) (.lf 29824593 30553383))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14278399 14278399) (.lf 15517573 15884474)) (.spT (.lf 14270458 14270458) (.lf 15510000 15876901))) (.lf 21543747 21543747)) (.spT (.spC (.spT (.lf 14262554 14262554) (.lf 15502434 15869398)) (.spT (.lf 14254689 14254689) (.lf 15494868 15861832))) (.lf 21537099 21537099))) (.spC (.spT (.lf 27359205 27359205) (.lf 29824586 30556181)) (.spT (.lf 27359885 27359885) (.lf 29824586 30556181)))) (.spT (.spC (.spT (.spC (.spT (.lf 14246862 14246862) (.lf 15487306 15851270)) (.spT (.lf 14239073 14239073) (.lf 15479744 15843707))) (.lf 21530634 21530634)) (.spT (.spC (.spT (.lf 14231321 14231321) (.lf 15472182 15834745)) (.spT (.lf 14223607 14223607) (.lf 15472182 15827183))) (.lf 21524352 21524352))) (.spC (.spT (.lf 27360772 27360772) (.lf 29839170 30562831)) (.spT (.lf 27361866 27361866) (.lf 29868310 30577401)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231883618120875696091748630528, 0, true⟩) (by decide +kernel) c4_B1a_sub_149_p0 c4_B1a_sub_149_p1) c4_B1a_sub_149_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩) (by decide +kernel) c4_B1a_sub_149_p3 c4_B1a_sub_149_p4) c4_B1a_sub_149_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩) (by decide +kernel) c4_B1a_sub_149_p6 c4_B1a_sub_149_p7) c4_B1a_sub_149_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩) (by decide +kernel) c4_B1a_sub_149_p9 c4_B1a_sub_149_p10) c4_B1a_sub_149_p11)))

private theorem c4_B1a_sub_150_p0 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41306005 41306005) (.lf 45836185 47418386)) (.spT (.lf 41306511 41306511) (.lf 45858577 47418386))) (.spC (.spT (.lf 41308549 41308549) (.lf 45880980 47418386)) (.spT (.lf 41312092 41312092) (.lf 45903382 47440788)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_150_p1 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41317119 41317119) (.lf 45925785 47440788)) (.spT (.lf 41323607 41323607) (.lf 45948210 47440788))) (.spC (.spT (.lf 41331532 41331532) (.lf 45970668 47463235)) (.spT (.lf 41340875 41340875) (.lf 45993125 47485693)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_150_p2 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41351615 41351615) (.lf 46037909 47508052)) (.spT (.lf 41363731 41363731) (.lf 46060388 47508052))) (.spC (.spT (.lf 41377204 41377204) (.lf 46082901 47530553)) (.spT (.lf 41392017 41392017) (.lf 46127926 47553065)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_150_p3 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41408151 41408151) (.lf 46172918 47575534)) (.spT (.lf 41425589 41425589) (.lf 46195463 47598079))) (.spC (.spT (.lf 41444313 41444313) (.lf 46240642 47620680)) (.spT (.lf 41464309 41464309) (.lf 46263231 47643269)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_150_p4 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41485560 41485560) (.lf 46307646 47664992)) (.spT (.lf 41508052 41508052) (.lf 46352891 47710237))) (.spC (.spT (.lf 41531769 41531769) (.lf 46398179 47732881)) (.spT (.lf 41556698 41556698) (.lf 46443512 47778214)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_150_p5 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41582824 41582824) (.lf 46488889 47800947)) (.spT (.lf 41610136 41610136) (.lf 46534311 47846369))) (.spC (.spT (.lf 41638620 41638620) (.lf 46579777 47869102)) (.spT (.lf 41668264 41668264) (.lf 46648042 47914612)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_150_p6 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41699057 41699057) (.lf 46693066 47959835)) (.spT (.lf 41730986 41730986) (.lf 46738709 47982657))) (.spC (.spT (.lf 41764041 41764041) (.lf 46784386 48028334)) (.spT (.lf 41798212 41798212) (.lf 46852951 48074044)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_150_p7 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41833488 41833488) (.lf 46898863 48119911)) (.spT (.lf 41869859 41869859) (.lf 46967630 48165755))) (.spC (.spT (.lf 41907316 41907316) (.lf 47013519 48211644)) (.spT (.lf 41945850 41945850) (.lf 47082420 48257578)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_150 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41306005 41306005) (.lf 45836185 47418386)) (.spT (.lf 41306511 41306511) (.lf 45858577 47418386))) (.spC (.spT (.lf 41308549 41308549) (.lf 45880980 47418386)) (.spT (.lf 41312092 41312092) (.lf 45903382 47440788)))) (.spC (.spC (.spT (.lf 41317119 41317119) (.lf 45925785 47440788)) (.spT (.lf 41323607 41323607) (.lf 45948210 47440788))) (.spC (.spT (.lf 41331532 41331532) (.lf 45970668 47463235)) (.spT (.lf 41340875 41340875) (.lf 45993125 47485693))))) (.spC (.spC (.spC (.spT (.lf 41351615 41351615) (.lf 46037909 47508052)) (.spT (.lf 41363731 41363731) (.lf 46060388 47508052))) (.spC (.spT (.lf 41377204 41377204) (.lf 46082901 47530553)) (.spT (.lf 41392017 41392017) (.lf 46127926 47553065)))) (.spC (.spC (.spT (.lf 41408151 41408151) (.lf 46172918 47575534)) (.spT (.lf 41425589 41425589) (.lf 46195463 47598079))) (.spC (.spT (.lf 41444313 41444313) (.lf 46240642 47620680)) (.spT (.lf 41464309 41464309) (.lf 46263231 47643269)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41485560 41485560) (.lf 46307646 47664992)) (.spT (.lf 41508052 41508052) (.lf 46352891 47710237))) (.spC (.spT (.lf 41531769 41531769) (.lf 46398179 47732881)) (.spT (.lf 41556698 41556698) (.lf 46443512 47778214)))) (.spC (.spC (.spT (.lf 41582824 41582824) (.lf 46488889 47800947)) (.spT (.lf 41610136 41610136) (.lf 46534311 47846369))) (.spC (.spT (.lf 41638620 41638620) (.lf 46579777 47869102)) (.spT (.lf 41668264 41668264) (.lf 46648042 47914612))))) (.spC (.spC (.spC (.spT (.lf 41699057 41699057) (.lf 46693066 47959835)) (.spT (.lf 41730986 41730986) (.lf 46738709 47982657))) (.spC (.spT (.lf 41764041 41764041) (.lf 46784386 48028334)) (.spT (.lf 41798212 41798212) (.lf 46852951 48074044)))) (.spC (.spC (.spT (.lf 41833488 41833488) (.lf 46898863 48119911)) (.spT (.lf 41869859 41869859) (.lf 46967630 48165755))) (.spC (.spT (.lf 41907316 41907316) (.lf 47013519 48211644)) (.spT (.lf 41945850 41945850) (.lf 47082420 48257578))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B1a_sub_150_p0 c4_B1a_sub_150_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B1a_sub_150_p2 c4_B1a_sub_150_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B1a_sub_150_p4 c4_B1a_sub_150_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B1a_sub_150_p6 c4_B1a_sub_150_p7)))

private theorem c4_B1a_sub_151_p0 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 67025532 69423786) (.lf 67091051 69620342)) (.lf 90175334 90175334)) (.spT (.lf 67222216 69712930) (.lf 90391650 90391650))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_151_p1 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.lf 67419285 69565909) (.lf 90617771 90617771)) (.spT (.lf 67584044 69691006) (.lf 90853464 90853464))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_151_p2 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67749197 69816491) (.lf 91098512 91098512)) (.spT (.lf 67948069 70090503) (.lf 91352717 91352717))) (.spC (.spT (.lf 67872388 70128914) (.lf 91615896 91615896)) (.spT (.lf 68192805 70293946) (.lf 91887878 91887878)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_151_p3 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68301874 70439785) (.lf 92168509 92168509)) (.spT (.lf 68502173 70639174) (.lf 92457647 92457647))) (.spC (.spT (.lf 68702929 70800210) (.lf 92755161 92755161)) (.spT (.lf 68938213 70995312) (.lf 93060932 93060932)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_151_p4 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.lf 69174697 71191492) (.lf 93374852 93374852)) (.spT (.spC (.lf 69445440 71421623) (.lf 69445440 71421623)) (.lf 93696823 93696823))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_151_p5 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 69683501 71619067) (.lf 69683501 71619067)) (.lf 94026757 94026757)) (.spT (.spC (.lf 69922026 71816857) (.lf 69922026 71816857)) (.lf 94364575 94364575))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_151 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 67025532 69423786) (.lf 67091051 69620342)) (.lf 90175334 90175334)) (.spT (.lf 67222216 69712930) (.lf 90391650 90391650))) (.spC (.spT (.lf 67419285 69565909) (.lf 90617771 90617771)) (.spT (.lf 67584044 69691006) (.lf 90853464 90853464)))) (.spC (.spC (.spT (.lf 67749197 69816491) (.lf 91098512 91098512)) (.spT (.lf 67948069 70090503) (.lf 91352717 91352717))) (.spC (.spT (.lf 67872388 70128914) (.lf 91615896 91615896)) (.spT (.lf 68192805 70293946) (.lf 91887878 91887878))))) (.spC (.spC (.spC (.spT (.lf 68301874 70439785) (.lf 92168509 92168509)) (.spT (.lf 68502173 70639174) (.lf 92457647 92457647))) (.spC (.spT (.lf 68702929 70800210) (.lf 92755161 92755161)) (.spT (.lf 68938213 70995312) (.lf 93060932 93060932)))) (.spC (.spC (.spT (.lf 69174697 71191492) (.lf 93374852 93374852)) (.spT (.spC (.lf 69445440 71421623) (.lf 69445440 71421623)) (.lf 93696823 93696823))) (.spC (.spT (.spC (.lf 69683501 71619067) (.lf 69683501 71619067)) (.lf 94026757 94026757)) (.spT (.spC (.lf 69922026 71816857) (.lf 69922026 71816857)) (.lf 94364575 94364575)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B1a_sub_151_p0 c4_B1a_sub_151_p1) c4_B1a_sub_151_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B1a_sub_151_p3 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B1a_sub_151_p4 c4_B1a_sub_151_p5)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14480885 14480885) (.lf 15677010 16072910)) (.spT (.lf 14471979 14471979) (.lf 15669356 16065255))) (.lf 21638223 21638223)) (.spT (.spC (.spT (.lf 14463114 14463114) (.lf 15661712 16056280)) (.spT (.lf 14454291 14454291) (.lf 15654061 16048629))) (.lf 21629285 21629285))) (.spC (.spT (.lf 27367660 27367660) (.lf 29774088 30556257)) (.spT (.lf 27365756 27365756) (.lf 29774088 30556257)))) (.spT (.spC (.spT (.spC (.spT (.lf 14445510 14445510) (.lf 15651311 16043152)) (.spT (.lf 14436770 14436770) (.lf 15643672 16035514))) (.lf 21620546 21620546)) (.spT (.spC (.spT (.lf 14428072 14428072) (.lf 15633251 16025128)) (.spT (.lf 14419415 14419415) (.lf 15625625 16017502))) (.lf 21612003 21612003))) (.spC (.spT (.lf 27364075 27364075) (.lf 29788633 30559019)) (.spT (.lf 27362615 27362615) (.lf 29788633 30559019))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14410799 14410799) (.lf 15617984 16007239)) (.spT (.lf 14402224 14402224) (.lf 15617984 15999620))) (.lf 21603655 21603655)) (.spT (.spC (.spT (.lf 14393689 14393689) (.lf 15610366 15992001)) (.spT (.lf 14385196 14385196) (.lf 15602747 15984383))) (.lf 21595501 21595501))) (.spC (.spT (.lf 27361374 27361374) (.lf 29788626 30550649)) (.spT (.lf 27360352 27360352) (.lf 29788626 30550649)))) (.spT (.spC (.spT (.spC (.spT (.lf 14376742 14376742) (.lf 15593370 15973674)) (.spT (.lf 14368329 14368329) (.lf 15585756 15966060))) (.lf 21587540 21587540)) (.spT (.spC (.spT (.lf 14359956 14359956) (.lf 15578157 15958531)) (.spT (.lf 14351623 14351623) (.lf 15570551 15950924))) (.lf 21579770 21579770))) (.spC (.spT (.lf 27359547 27359547) (.lf 29806638 30550626)) (.spT (.lf 27358958 27358958) (.lf 29806638 30550626)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14343330 14343330) (.lf 15570619 15947200)) (.spT (.lf 14335077 14335077) (.lf 15555443 15932024))) (.lf 21572190 21572190)) (.spT (.spC (.spT (.lf 14326863 14326863) (.lf 15555458 15932103)) (.spT (.lf 14318688 14318688) (.lf 15540296 15916942))) (.lf 21564799 21564799))) (.spC (.spT (.lf 27358583 27358583) (.lf 29810016 30553383)) (.spT (.lf 27358421 27358421) (.lf 29824593 30553383)))) (.spT (.spC (.spT (.spC (.spT (.lf 14310552 14310552) (.lf 15540296 15911326)) (.spT (.lf 14302456 14302456) (.lf 15532716 15903746))) (.lf 21557595 21557595)) (.spT (.spC (.spT (.lf 14294398 14294398) (.lf 15525150 15896250)) (.spT (.lf 14286380 14286380) (.lf 15517577 15888677))) (.lf 21550578 21550578))) (.spC (.spT (.lf 27358472 27358472) (.lf 29824593 30553383)) (.spT (.lf 27358734 27358734) (.lf 29824593 30553383))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14278399 14278399) (.lf 15517573 15884474)) (.spT (.lf 14270458 14270458) (.lf 15510000 15876901))) (.lf 21543747 21543747)) (.spT (.spC (.spT (.lf 14262554 14262554) (.lf 15502434 15869398)) (.spT (.lf 14254689 14254689) (.lf 15494868 15861832))) (.lf 21537099 21537099))) (.spC (.spT (.lf 27359205 27359205) (.lf 29824586 30556181)) (.spT (.lf 27359885 27359885) (.lf 29824586 30556181)))) (.spT (.spC (.spT (.spC (.spT (.lf 14246862 14246862) (.lf 15487306 15851270)) (.spT (.lf 14239073 14239073) (.lf 15479744 15843707))) (.lf 21530634 21530634)) (.spT (.spC (.spT (.lf 14231321 14231321) (.lf 15472182 15834745)) (.spT (.lf 14223607 14223607) (.lf 15472182 15827183))) (.lf 21524352 21524352))) (.spC (.spT (.lf 27360772 27360772) (.lf 29839170 30562831)) (.spT (.lf 27361866 27361866) (.lf 29868310 30577401)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41306005 41306005) (.lf 45836185 47418386)) (.spT (.lf 41306511 41306511) (.lf 45858577 47418386))) (.spC (.spT (.lf 41308549 41308549) (.lf 45880980 47418386)) (.spT (.lf 41312092 41312092) (.lf 45903382 47440788)))) (.spC (.spC (.spT (.lf 41317119 41317119) (.lf 45925785 47440788)) (.spT (.lf 41323607 41323607) (.lf 45948210 47440788))) (.spC (.spT (.lf 41331532 41331532) (.lf 45970668 47463235)) (.spT (.lf 41340875 41340875) (.lf 45993125 47485693))))) (.spC (.spC (.spC (.spT (.lf 41351615 41351615) (.lf 46037909 47508052)) (.spT (.lf 41363731 41363731) (.lf 46060388 47508052))) (.spC (.spT (.lf 41377204 41377204) (.lf 46082901 47530553)) (.spT (.lf 41392017 41392017) (.lf 46127926 47553065)))) (.spC (.spC (.spT (.lf 41408151 41408151) (.lf 46172918 47575534)) (.spT (.lf 41425589 41425589) (.lf 46195463 47598079))) (.spC (.spT (.lf 41444313 41444313) (.lf 46240642 47620680)) (.spT (.lf 41464309 41464309) (.lf 46263231 47643269)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41485560 41485560) (.lf 46307646 47664992)) (.spT (.lf 41508052 41508052) (.lf 46352891 47710237))) (.spC (.spT (.lf 41531769 41531769) (.lf 46398179 47732881)) (.spT (.lf 41556698 41556698) (.lf 46443512 47778214)))) (.spC (.spC (.spT (.lf 41582824 41582824) (.lf 46488889 47800947)) (.spT (.lf 41610136 41610136) (.lf 46534311 47846369))) (.spC (.spT (.lf 41638620 41638620) (.lf 46579777 47869102)) (.spT (.lf 41668264 41668264) (.lf 46648042 47914612))))) (.spC (.spC (.spC (.spT (.lf 41699057 41699057) (.lf 46693066 47959835)) (.spT (.lf 41730986 41730986) (.lf 46738709 47982657))) (.spC (.spT (.lf 41764041 41764041) (.lf 46784386 48028334)) (.spT (.lf 41798212 41798212) (.lf 46852951 48074044)))) (.spC (.spC (.spT (.lf 41833488 41833488) (.lf 46898863 48119911)) (.spT (.lf 41869859 41869859) (.lf 46967630 48165755))) (.spC (.spT (.lf 41907316 41907316) (.lf 47013519 48211644)) (.spT (.lf 41945850 41945850) (.lf 47082420 48257578))))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 67025532 69423786) (.lf 67091051 69620342)) (.lf 90175334 90175334)) (.spT (.lf 67222216 69712930) (.lf 90391650 90391650))) (.spC (.spT (.lf 67419285 69565909) (.lf 90617771 90617771)) (.spT (.lf 67584044 69691006) (.lf 90853464 90853464)))) (.spC (.spC (.spT (.lf 67749197 69816491) (.lf 91098512 91098512)) (.spT (.lf 67948069 70090503) (.lf 91352717 91352717))) (.spC (.spT (.lf 67872388 70128914) (.lf 91615896 91615896)) (.spT (.lf 68192805 70293946) (.lf 91887878 91887878))))) (.spC (.spC (.spC (.spT (.lf 68301874 70439785) (.lf 92168509 92168509)) (.spT (.lf 68502173 70639174) (.lf 92457647 92457647))) (.spC (.spT (.lf 68702929 70800210) (.lf 92755161 92755161)) (.spT (.lf 68938213 70995312) (.lf 93060932 93060932)))) (.spC (.spC (.spT (.lf 69174697 71191492) (.lf 93374852 93374852)) (.spT (.spC (.lf 69445440 71421623) (.lf 69445440 71421623)) (.lf 93696823 93696823))) (.spC (.spT (.spC (.lf 69683501 71619067) (.lf 69683501 71619067)) (.lf 94026757 94026757)) (.spT (.spC (.lf 69922026 71816857) (.lf 69922026 71816857)) (.lf 94364575 94364575)))))) = true) :=
  ⟨c4_B1a_sub_148, c4_B1a_sub_149, c4_B1a_sub_150, c4_B1a_sub_151⟩
