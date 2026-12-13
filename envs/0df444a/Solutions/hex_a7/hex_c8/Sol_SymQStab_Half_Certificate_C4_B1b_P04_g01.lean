-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P04_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:41:00.090896+00:00
-- url     : https://prove2.me/submissions/89ea4351-6290-4b69-a96e-4d8790f5f6ff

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

private theorem c4_B1b_sub_78_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12156615 12156615) (.lf 12846951 13994495)) (.spT (.lf 12134108 12134108) (.lf 12821921 13969465))) (.lf 18695563 18695563)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_78_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12111719 12111719) (.lf 12803111 13951319)) (.spT (.lf 12089448 12089448) (.lf 12784393 13932601))) (.lf 18645335 18645335)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_78_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23935736 23935736) (.lf 25314930 27609280)) (.spT (.lf 23881149 23881149) (.lf 25265487 27559836))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_78_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12067294 12067294) (.lf 12759490 13903163)) (.spT (.lf 12045255 12045255) (.lf 12734606 13878279))) (.lf 18595679 18595679)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_78_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12023331 12023331) (.lf 12715906 13859001)) (.spT (.lf 12001521 12001521) (.lf 12691095 13834190))) (.lf 18546585 18546585)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_78_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23827215 23827215) (.lf 25203984 27496101)) (.spT (.lf 23773924 23773924) (.lf 25154781 27446898))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_78_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11979824 11979824) (.lf 12672570 13811722)) (.spT (.lf 11958239 11958239) (.lf 12647843 13786995))) (.lf 18498044 18498044)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_78_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11936766 11936766) (.lf 12629282 13768998)) (.spT (.lf 11915403 11915403) (.lf 12604616 13744331))) (.lf 18450049 18450049)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_78_p8 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23721266 23721266) (.lf 25098481 27395406)) (.spT (.lf 23669232 23669232) (.lf 25049412 27346338))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_78_p9 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11894149 11894149) (.lf 12586206 13719022)) (.spT (.lf 11873005 11873005) (.lf 12567760 13700576))) (.lf 18402590 18402590)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_78_p10 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11851968 11851968) (.lf 12549296 13676654)) (.spT (.lf 11831039 11831039) (.lf 12530905 13652132))) (.lf 18355660 18355660)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_78_p11 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23617812 23617812) (.lf 24988376 27285418)) (.spT (.lf 23566996 23566996) (.lf 24939546 27236589))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_78 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12156615 12156615) (.lf 12846951 13994495)) (.spT (.lf 12134108 12134108) (.lf 12821921 13969465))) (.lf 18695563 18695563)) (.spT (.spC (.spT (.lf 12111719 12111719) (.lf 12803111 13951319)) (.spT (.lf 12089448 12089448) (.lf 12784393 13932601))) (.lf 18645335 18645335))) (.spC (.spT (.lf 23935736 23935736) (.lf 25314930 27609280)) (.spT (.lf 23881149 23881149) (.lf 25265487 27559836)))) (.spT (.spC (.spT (.spC (.spT (.lf 12067294 12067294) (.lf 12759490 13903163)) (.spT (.lf 12045255 12045255) (.lf 12734606 13878279))) (.lf 18595679 18595679)) (.spT (.spC (.spT (.lf 12023331 12023331) (.lf 12715906 13859001)) (.spT (.lf 12001521 12001521) (.lf 12691095 13834190))) (.lf 18546585 18546585))) (.spC (.spT (.lf 23827215 23827215) (.lf 25203984 27496101)) (.spT (.lf 23773924 23773924) (.lf 25154781 27446898))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11979824 11979824) (.lf 12672570 13811722)) (.spT (.lf 11958239 11958239) (.lf 12647843 13786995))) (.lf 18498044 18498044)) (.spT (.spC (.spT (.lf 11936766 11936766) (.lf 12629282 13768998)) (.spT (.lf 11915403 11915403) (.lf 12604616 13744331))) (.lf 18450049 18450049))) (.spC (.spT (.lf 23721266 23721266) (.lf 25098481 27395406)) (.spT (.lf 23669232 23669232) (.lf 25049412 27346338)))) (.spT (.spC (.spT (.spC (.spT (.lf 11894149 11894149) (.lf 12586206 13719022)) (.spT (.lf 11873005 11873005) (.lf 12567760 13700576))) (.lf 18402590 18402590)) (.spT (.spC (.spT (.lf 11851968 11851968) (.lf 12549296 13676654)) (.spT (.lf 11831039 11831039) (.lf 12530905 13652132))) (.lf 18355660 18355660))) (.spC (.spT (.lf 23617812 23617812) (.lf 24988376 27285418)) (.spT (.lf 23566996 23566996) (.lf 24939546 27236589)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩) (by decide +kernel) c4_B1b_sub_78_p0 c4_B1b_sub_78_p1) c4_B1b_sub_78_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩) (by decide +kernel) c4_B1b_sub_78_p3 c4_B1b_sub_78_p4) c4_B1b_sub_78_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩) (by decide +kernel) c4_B1b_sub_78_p6 c4_B1b_sub_78_p7) c4_B1b_sub_78_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩) (by decide +kernel) c4_B1b_sub_78_p9 c4_B1b_sub_78_p10) c4_B1b_sub_78_p11)))

private theorem c4_B1b_sub_79_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11810216 11810216) (.lf 12508338 13631853)) (.spT (.lf 11789499 11789499) (.lf 12483884 13601286))) (.lf 18309251 18309251)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_79_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11768886 11768886) (.lf 12465618 13581168)) (.spT (.lf 11748378 11748378) (.lf 12453420 13568971))) (.lf 18263354 18263354)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_79_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23516776 23516776) (.lf 24886129 27175632)) (.spT (.lf 23467142 23467142) (.lf 24837524 27114875))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_79_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11727972 11727972) (.lf 12427180 13541583)) (.spT (.lf 11707669 11707669) (.lf 12415021 13523343))) (.lf 18217963 18217963)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_79_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11687468 11687468) (.lf 12384755 13491250)) (.spT (.lf 11667368 11667368) (.lf 12372625 13479120))) (.lf 18173069 18173069)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_79_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23418087 23418087) (.lf 24801212 27057339)) (.spT (.lf 23369600 23369600) (.lf 24752795 27008923))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_79_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11647368 11647368) (.lf 12348447 13452542)) (.spT (.lf 11627467 11627467) (.lf 12336353 13428353))) (.lf 18128666 18128666)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_79_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11607665 11607665) (.lf 12312258 13402314)) (.spT (.lf 11587962 11587962) (.lf 12288117 13390243))) (.lf 18084746 18084746)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_79_p8 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23321675 23321675) (.lf 24704355 26951395)) (.spT (.lf 23274302 23274302) (.lf 24668184 26903168))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_79_p9 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11568355 11568355) (.lf 12280257 13364627)) (.spT (.lf 11548845 11548845) (.lf 12262206 13340560))) (.lf 18041302 18041302)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_79_p10 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11529431 11529431) (.lf 12238350 13322192)) (.spT (.lf 11510112 11510112) (.lf 12214354 13286197))) (.lf 17998327 17998327)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_79_p11 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23227473 23227473) (.lf 24608112 26845840)) (.spT (.lf 23181181 23181181) (.lf 24572100 26785820))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_79 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11810216 11810216) (.lf 12508338 13631853)) (.spT (.lf 11789499 11789499) (.lf 12483884 13601286))) (.lf 18309251 18309251)) (.spT (.spC (.spT (.lf 11768886 11768886) (.lf 12465618 13581168)) (.spT (.lf 11748378 11748378) (.lf 12453420 13568971))) (.lf 18263354 18263354))) (.spC (.spT (.lf 23516776 23516776) (.lf 24886129 27175632)) (.spT (.lf 23467142 23467142) (.lf 24837524 27114875)))) (.spT (.spC (.spT (.spC (.spT (.lf 11727972 11727972) (.lf 12427180 13541583)) (.spT (.lf 11707669 11707669) (.lf 12415021 13523343))) (.lf 18217963 18217963)) (.spT (.spC (.spT (.lf 11687468 11687468) (.lf 12384755 13491250)) (.spT (.lf 11667368 11667368) (.lf 12372625 13479120))) (.lf 18173069 18173069))) (.spC (.spT (.lf 23418087 23418087) (.lf 24801212 27057339)) (.spT (.lf 23369600 23369600) (.lf 24752795 27008923))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11647368 11647368) (.lf 12348447 13452542)) (.spT (.lf 11627467 11627467) (.lf 12336353 13428353))) (.lf 18128666 18128666)) (.spT (.spC (.spT (.lf 11607665 11607665) (.lf 12312258 13402314)) (.spT (.lf 11587962 11587962) (.lf 12288117 13390243))) (.lf 18084746 18084746))) (.spC (.spT (.lf 23321675 23321675) (.lf 24704355 26951395)) (.spT (.lf 23274302 23274302) (.lf 24668184 26903168)))) (.spT (.spC (.spT (.spC (.spT (.lf 11568355 11568355) (.lf 12280257 13364627)) (.spT (.lf 11548845 11548845) (.lf 12262206 13340560))) (.lf 18041302 18041302)) (.spT (.spC (.spT (.lf 11529431 11529431) (.lf 12238350 13322192)) (.spT (.lf 11510112 11510112) (.lf 12214354 13286197))) (.lf 17998327 17998327))) (.spC (.spT (.lf 23227473 23227473) (.lf 24608112 26845840)) (.spT (.lf 23181181 23181181) (.lf 24572100 26785820)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩) (by decide +kernel) c4_B1b_sub_79_p0 c4_B1b_sub_79_p1) c4_B1b_sub_79_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩) (by decide +kernel) c4_B1b_sub_79_p3 c4_B1b_sub_79_p4) c4_B1b_sub_79_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩) (by decide +kernel) c4_B1b_sub_79_p6 c4_B1b_sub_79_p7) c4_B1b_sub_79_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩) (by decide +kernel) c4_B1b_sub_79_p9 c4_B1b_sub_79_p10) c4_B1b_sub_79_p11)))

private theorem c4_B1b_sub_80_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11490888 11490888) (.lf 12202647 13279213)) (.spT (.lf 11471758 11471758) (.lf 12184772 13261339))) (.lf 17955815 17955815)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_80_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11452720 11452720) (.lf 12167036 13238296)) (.spT (.lf 11433776 11433776) (.lf 12155155 13220473))) (.lf 17913759 17913759)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_80_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23135418 23135418) (.lf 24535611 26747262)) (.spT (.lf 23090177 23090177) (.lf 24487806 26687507))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_80_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11414923 11414923) (.lf 12133451 13196388)) (.spT (.lf 11396161 11396161) (.lf 12109845 13172782))) (.lf 17872152 17872152)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_80_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11377490 11377490) (.lf 12095954 13155670)) (.spT (.lf 11358908 11358908) (.lf 12078218 13137934))) (.lf 17830987 17830987)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_80_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23045449 23045449) (.lf 24444680 26637857)) (.spT (.lf 23001227 23001227) (.lf 24408855 26590091))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_80_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11340416 11340416) (.lf 12060619 13113041)) (.spT (.lf 11322013 11322013) (.lf 12048818 13095339))) (.lf 17790260 17790260)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_80_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11303697 11303697) (.lf 12031238 13077227)) (.spT (.lf 11285469 11285469) (.lf 12013588 13053694))) (.lf 17749963 17749963)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_80_p8 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22957505 22957505) (.lf 24373354 26543362)) (.spT (.lf 22914275 22914275) (.lf 24325773 26495781))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_80_p9 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11267328 11267328) (.lf 11986447 13035700)) (.spT (.lf 11249272 11249272) (.lf 11974764 13018176))) (.lf 17710090 17710090)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_80_p10 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11231303 11231303) (.lf 11957198 12999923)) (.spT (.lf 11213418 11213418) (.lf 11945543 12976614))) (.lf 17670636 17670636)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_80_p11 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22871531 22871531) (.lf 24290180 26439477)) (.spT (.lf 22829265 22829265) (.lf 24242785 26392081))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_80 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11490888 11490888) (.lf 12202647 13279213)) (.spT (.lf 11471758 11471758) (.lf 12184772 13261339))) (.lf 17955815 17955815)) (.spT (.spC (.spT (.lf 11452720 11452720) (.lf 12167036 13238296)) (.spT (.lf 11433776 11433776) (.lf 12155155 13220473))) (.lf 17913759 17913759))) (.spC (.spT (.lf 23135418 23135418) (.lf 24535611 26747262)) (.spT (.lf 23090177 23090177) (.lf 24487806 26687507)))) (.spT (.spC (.spT (.spC (.spT (.lf 11414923 11414923) (.lf 12133451 13196388)) (.spT (.lf 11396161 11396161) (.lf 12109845 13172782))) (.lf 17872152 17872152)) (.spT (.spC (.spT (.lf 11377490 11377490) (.lf 12095954 13155670)) (.spT (.lf 11358908 11358908) (.lf 12078218 13137934))) (.lf 17830987 17830987))) (.spC (.spT (.lf 23045449 23045449) (.lf 24444680 26637857)) (.spT (.lf 23001227 23001227) (.lf 24408855 26590091))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11340416 11340416) (.lf 12060619 13113041)) (.spT (.lf 11322013 11322013) (.lf 12048818 13095339))) (.lf 17790260 17790260)) (.spT (.spC (.spT (.lf 11303697 11303697) (.lf 12031238 13077227)) (.spT (.lf 11285469 11285469) (.lf 12013588 13053694))) (.lf 17749963 17749963))) (.spC (.spT (.lf 22957505 22957505) (.lf 24373354 26543362)) (.spT (.lf 22914275 22914275) (.lf 24325773 26495781)))) (.spT (.spC (.spT (.spC (.spT (.lf 11267328 11267328) (.lf 11986447 13035700)) (.spT (.lf 11249272 11249272) (.lf 11974764 13018176))) (.lf 17710090 17710090)) (.spT (.spC (.spT (.lf 11231303 11231303) (.lf 11957198 12999923)) (.spT (.lf 11213418 11213418) (.lf 11945543 12976614))) (.lf 17670636 17670636))) (.spC (.spT (.lf 22871531 22871531) (.lf 24290180 26439477)) (.spT (.lf 22829265 22829265) (.lf 24242785 26392081)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩) (by decide +kernel) c4_B1b_sub_80_p0 c4_B1b_sub_80_p1) c4_B1b_sub_80_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩) (by decide +kernel) c4_B1b_sub_80_p3 c4_B1b_sub_80_p4) c4_B1b_sub_80_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩) (by decide +kernel) c4_B1b_sub_80_p6 c4_B1b_sub_80_p7) c4_B1b_sub_80_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩) (by decide +kernel) c4_B1b_sub_80_p9 c4_B1b_sub_80_p10) c4_B1b_sub_80_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12156615 12156615) (.lf 12846951 13994495)) (.spT (.lf 12134108 12134108) (.lf 12821921 13969465))) (.lf 18695563 18695563)) (.spT (.spC (.spT (.lf 12111719 12111719) (.lf 12803111 13951319)) (.spT (.lf 12089448 12089448) (.lf 12784393 13932601))) (.lf 18645335 18645335))) (.spC (.spT (.lf 23935736 23935736) (.lf 25314930 27609280)) (.spT (.lf 23881149 23881149) (.lf 25265487 27559836)))) (.spT (.spC (.spT (.spC (.spT (.lf 12067294 12067294) (.lf 12759490 13903163)) (.spT (.lf 12045255 12045255) (.lf 12734606 13878279))) (.lf 18595679 18595679)) (.spT (.spC (.spT (.lf 12023331 12023331) (.lf 12715906 13859001)) (.spT (.lf 12001521 12001521) (.lf 12691095 13834190))) (.lf 18546585 18546585))) (.spC (.spT (.lf 23827215 23827215) (.lf 25203984 27496101)) (.spT (.lf 23773924 23773924) (.lf 25154781 27446898))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11979824 11979824) (.lf 12672570 13811722)) (.spT (.lf 11958239 11958239) (.lf 12647843 13786995))) (.lf 18498044 18498044)) (.spT (.spC (.spT (.lf 11936766 11936766) (.lf 12629282 13768998)) (.spT (.lf 11915403 11915403) (.lf 12604616 13744331))) (.lf 18450049 18450049))) (.spC (.spT (.lf 23721266 23721266) (.lf 25098481 27395406)) (.spT (.lf 23669232 23669232) (.lf 25049412 27346338)))) (.spT (.spC (.spT (.spC (.spT (.lf 11894149 11894149) (.lf 12586206 13719022)) (.spT (.lf 11873005 11873005) (.lf 12567760 13700576))) (.lf 18402590 18402590)) (.spT (.spC (.spT (.lf 11851968 11851968) (.lf 12549296 13676654)) (.spT (.lf 11831039 11831039) (.lf 12530905 13652132))) (.lf 18355660 18355660))) (.spC (.spT (.lf 23617812 23617812) (.lf 24988376 27285418)) (.spT (.lf 23566996 23566996) (.lf 24939546 27236589)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11810216 11810216) (.lf 12508338 13631853)) (.spT (.lf 11789499 11789499) (.lf 12483884 13601286))) (.lf 18309251 18309251)) (.spT (.spC (.spT (.lf 11768886 11768886) (.lf 12465618 13581168)) (.spT (.lf 11748378 11748378) (.lf 12453420 13568971))) (.lf 18263354 18263354))) (.spC (.spT (.lf 23516776 23516776) (.lf 24886129 27175632)) (.spT (.lf 23467142 23467142) (.lf 24837524 27114875)))) (.spT (.spC (.spT (.spC (.spT (.lf 11727972 11727972) (.lf 12427180 13541583)) (.spT (.lf 11707669 11707669) (.lf 12415021 13523343))) (.lf 18217963 18217963)) (.spT (.spC (.spT (.lf 11687468 11687468) (.lf 12384755 13491250)) (.spT (.lf 11667368 11667368) (.lf 12372625 13479120))) (.lf 18173069 18173069))) (.spC (.spT (.lf 23418087 23418087) (.lf 24801212 27057339)) (.spT (.lf 23369600 23369600) (.lf 24752795 27008923))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11647368 11647368) (.lf 12348447 13452542)) (.spT (.lf 11627467 11627467) (.lf 12336353 13428353))) (.lf 18128666 18128666)) (.spT (.spC (.spT (.lf 11607665 11607665) (.lf 12312258 13402314)) (.spT (.lf 11587962 11587962) (.lf 12288117 13390243))) (.lf 18084746 18084746))) (.spC (.spT (.lf 23321675 23321675) (.lf 24704355 26951395)) (.spT (.lf 23274302 23274302) (.lf 24668184 26903168)))) (.spT (.spC (.spT (.spC (.spT (.lf 11568355 11568355) (.lf 12280257 13364627)) (.spT (.lf 11548845 11548845) (.lf 12262206 13340560))) (.lf 18041302 18041302)) (.spT (.spC (.spT (.lf 11529431 11529431) (.lf 12238350 13322192)) (.spT (.lf 11510112 11510112) (.lf 12214354 13286197))) (.lf 17998327 17998327))) (.spC (.spT (.lf 23227473 23227473) (.lf 24608112 26845840)) (.spT (.lf 23181181 23181181) (.lf 24572100 26785820)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11490888 11490888) (.lf 12202647 13279213)) (.spT (.lf 11471758 11471758) (.lf 12184772 13261339))) (.lf 17955815 17955815)) (.spT (.spC (.spT (.lf 11452720 11452720) (.lf 12167036 13238296)) (.spT (.lf 11433776 11433776) (.lf 12155155 13220473))) (.lf 17913759 17913759))) (.spC (.spT (.lf 23135418 23135418) (.lf 24535611 26747262)) (.spT (.lf 23090177 23090177) (.lf 24487806 26687507)))) (.spT (.spC (.spT (.spC (.spT (.lf 11414923 11414923) (.lf 12133451 13196388)) (.spT (.lf 11396161 11396161) (.lf 12109845 13172782))) (.lf 17872152 17872152)) (.spT (.spC (.spT (.lf 11377490 11377490) (.lf 12095954 13155670)) (.spT (.lf 11358908 11358908) (.lf 12078218 13137934))) (.lf 17830987 17830987))) (.spC (.spT (.lf 23045449 23045449) (.lf 24444680 26637857)) (.spT (.lf 23001227 23001227) (.lf 24408855 26590091))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11340416 11340416) (.lf 12060619 13113041)) (.spT (.lf 11322013 11322013) (.lf 12048818 13095339))) (.lf 17790260 17790260)) (.spT (.spC (.spT (.lf 11303697 11303697) (.lf 12031238 13077227)) (.spT (.lf 11285469 11285469) (.lf 12013588 13053694))) (.lf 17749963 17749963))) (.spC (.spT (.lf 22957505 22957505) (.lf 24373354 26543362)) (.spT (.lf 22914275 22914275) (.lf 24325773 26495781)))) (.spT (.spC (.spT (.spC (.spT (.lf 11267328 11267328) (.lf 11986447 13035700)) (.spT (.lf 11249272 11249272) (.lf 11974764 13018176))) (.lf 17710090 17710090)) (.spT (.spC (.spT (.lf 11231303 11231303) (.lf 11957198 12999923)) (.spT (.lf 11213418 11213418) (.lf 11945543 12976614))) (.lf 17670636 17670636))) (.spC (.spT (.lf 22871531 22871531) (.lf 24290180 26439477)) (.spT (.lf 22829265 22829265) (.lf 24242785 26392081)))))) = true) :=
  ⟨c4_B1b_sub_78, c4_B1b_sub_79, c4_B1b_sub_80⟩
