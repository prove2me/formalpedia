-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P06_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:34:45.818057+00:00
-- url     : https://prove2.me/submissions/00b96b76-d564-43b5-b299-3d91592ea034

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

private theorem c4_B0d_sub_110_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218227592062508844934267666432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14791607 14791607) (.lf 15722387 16321829)) (.spT (.lf 14774424 14774424) (.lf 15707078 16306520))) (.lf 21018911 21018911)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_110_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218227592062508844934267666432, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14757305 14757305) (.lf 15691679 16297732)) (.spT (.lf 14740247 14740247) (.lf 15676400 16274814))) (.lf 20984524 20984524)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_110_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26007633 26007633) (.lf 27922443 29031485)) (.spT (.lf 25973128 25973128) (.lf 27881620 28990663))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_110_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218304963314964181201448861696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14723252 14723252) (.lf 15653466 16257780)) (.spT (.lf 14706318 14706318) (.lf 15638209 16234895))) (.lf 20950419 20950419)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_110_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218304963314964181201448861696, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14689446 14689446) (.lf 15622863 16218515)) (.spT (.lf 14672635 14672635) (.lf 15607636 16203288))) (.lf 20916592 20916592)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_110_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25938932 25938932) (.lf 27854339 28965238)) (.spT (.lf 25905040 25905040) (.lf 27827191 28938089))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_110_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218382334567419517468630056960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14655884 14655884) (.lf 15592417 16188856)) (.spT (.lf 14639194 14639194) (.lf 15577219 16166060))) (.lf 20883042 20883042)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_110_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218382334567419517468630056960, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14622564 14622564) (.lf 15561903 16150941)) (.spT (.lf 14605993 14605993) (.lf 15546735 16135774))) (.lf 20849764 20849764)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_110_p8 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25871450 25871450) (.lf 27786388 28883124)) (.spT (.lf 25838158 25838158) (.lf 27745785 28856055))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_110_p9 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218459705819874853735811252224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14589483 14589483) (.lf 15531613 16118938)) (.spT (.lf 14573031 14573031) (.lf 15508894 16096220))) (.lf 20816757 20816757)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_110_p10 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218459705819874853735811252224, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14556638 14556638) (.lf 15493630 16081153)) (.spT (.lf 14540304 14540304) (.lf 15478515 16066037))) (.lf 20784017 20784017)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_110_p11 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25805163 25805163) (.lf 27732151 28830739)) (.spT (.lf 25772459 25772459) (.lf 27678145 28776733))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_110 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14791607 14791607) (.lf 15722387 16321829)) (.spT (.lf 14774424 14774424) (.lf 15707078 16306520))) (.lf 21018911 21018911)) (.spT (.spC (.spT (.lf 14757305 14757305) (.lf 15691679 16297732)) (.spT (.lf 14740247 14740247) (.lf 15676400 16274814))) (.lf 20984524 20984524))) (.spC (.spT (.lf 26007633 26007633) (.lf 27922443 29031485)) (.spT (.lf 25973128 25973128) (.lf 27881620 28990663)))) (.spT (.spC (.spT (.spC (.spT (.lf 14723252 14723252) (.lf 15653466 16257780)) (.spT (.lf 14706318 14706318) (.lf 15638209 16234895))) (.lf 20950419 20950419)) (.spT (.spC (.spT (.lf 14689446 14689446) (.lf 15622863 16218515)) (.spT (.lf 14672635 14672635) (.lf 15607636 16203288))) (.lf 20916592 20916592))) (.spC (.spT (.lf 25938932 25938932) (.lf 27854339 28965238)) (.spT (.lf 25905040 25905040) (.lf 27827191 28938089))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14655884 14655884) (.lf 15592417 16188856)) (.spT (.lf 14639194 14639194) (.lf 15577219 16166060))) (.lf 20883042 20883042)) (.spT (.spC (.spT (.lf 14622564 14622564) (.lf 15561903 16150941)) (.spT (.lf 14605993 14605993) (.lf 15546735 16135774))) (.lf 20849764 20849764))) (.spC (.spT (.lf 25871450 25871450) (.lf 27786388 28883124)) (.spT (.lf 25838158 25838158) (.lf 27745785 28856055)))) (.spT (.spC (.spT (.spC (.spT (.lf 14589483 14589483) (.lf 15531613 16118938)) (.spT (.lf 14573031 14573031) (.lf 15508894 16096220))) (.lf 20816757 20816757)) (.spT (.spC (.spT (.lf 14556638 14556638) (.lf 15493630 16081153)) (.spT (.lf 14540304 14540304) (.lf 15478515 16066037))) (.lf 20784017 20784017))) (.spC (.spT (.lf 25805163 25805163) (.lf 27732151 28830739)) (.spT (.lf 25772459 25772459) (.lf 27678145 28776733)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218227592062508844934267666432, 0, true⟩) (by decide +kernel) c4_B0d_sub_110_p0 c4_B0d_sub_110_p1) c4_B0d_sub_110_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218304963314964181201448861696, 0, true⟩) (by decide +kernel) c4_B0d_sub_110_p3 c4_B0d_sub_110_p4) c4_B0d_sub_110_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218382334567419517468630056960, 0, true⟩) (by decide +kernel) c4_B0d_sub_110_p6 c4_B0d_sub_110_p7) c4_B0d_sub_110_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218459705819874853735811252224, 0, true⟩) (by decide +kernel) c4_B0d_sub_110_p9 c4_B0d_sub_110_p10) c4_B0d_sub_110_p11)))

private theorem c4_B0d_sub_111_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218537077072330190002992447488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14524028 14524028) (.lf 15470124 16050925)) (.spT (.lf 14507810 14507810) (.lf 15447485 16028286))) (.lf 20751542 20751542)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_111_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218537077072330190002992447488, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14491650 14491650) (.lf 15432422 16013418)) (.spT (.lf 14475547 14475547) (.lf 15409827 15990823))) (.lf 20719328 20719328)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_111_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25740045 25740045) (.lf 27659620 28749487)) (.spT (.lf 25707918 25707918) (.lf 27632608 28722475))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_111_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218614448324785526270173642752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14459501 14459501) (.lf 15402287 15981673)) (.spT (.lf 14443512 14443512) (.lf 15379737 15959122))) (.lf 20687375 20687375)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_111_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218614448324785526270173642752, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14427579 14427579) (.lf 15372231 15950565)) (.spT (.lf 14411703 14411703) (.lf 15357219 15928047))) (.lf 20655678 20655678)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_111_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25676075 25676075) (.lf 27605597 28683758)) (.spT (.lf 25644512 25644512) (.lf 27578665 28656826))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_111_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218691819577240862537354838016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14395883 14395883) (.lf 15337455 15914046)) (.spT (.lf 14380118 14380118) (.lf 15329977 15899090))) (.lf 20624235 20624235)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_111_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218691819577240862537354838016, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14364409 14364409) (.lf 15314963 15884270)) (.spT (.lf 14348755 14348755) (.lf 15300036 15869343))) (.lf 20593044 20593044)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_111_p8 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25613228 25613228) (.lf 27538305 28604862)) (.spT (.lf 25582219 25582219) (.lf 27511439 28577995))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_111_p9 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218769190829696198804536033280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14333156 14333156) (.lf 15275962 15856090)) (.spT (.lf 14317611 14317611) (.lf 15268510 15833735))) (.lf 20562102 20562102)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_111_p10 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218769190829696198804536033280, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14302120 14302120) (.lf 15253672 15817871)) (.spT (.lf 14286684 14286684) (.lf 15238791 15802989))) (.lf 20531407 20531407)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_111_p11 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25551483 25551483) (.lf 27497973 28564032)) (.spT (.lf 25521016 25521016) (.lf 27457771 28523831))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_111 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14524028 14524028) (.lf 15470124 16050925)) (.spT (.lf 14507810 14507810) (.lf 15447485 16028286))) (.lf 20751542 20751542)) (.spT (.spC (.spT (.lf 14491650 14491650) (.lf 15432422 16013418)) (.spT (.lf 14475547 14475547) (.lf 15409827 15990823))) (.lf 20719328 20719328))) (.spC (.spT (.lf 25740045 25740045) (.lf 27659620 28749487)) (.spT (.lf 25707918 25707918) (.lf 27632608 28722475)))) (.spT (.spC (.spT (.spC (.spT (.lf 14459501 14459501) (.lf 15402287 15981673)) (.spT (.lf 14443512 14443512) (.lf 15379737 15959122))) (.lf 20687375 20687375)) (.spT (.spC (.spT (.lf 14427579 14427579) (.lf 15372231 15950565)) (.spT (.lf 14411703 14411703) (.lf 15357219 15928047))) (.lf 20655678 20655678))) (.spC (.spT (.lf 25676075 25676075) (.lf 27605597 28683758)) (.spT (.lf 25644512 25644512) (.lf 27578665 28656826))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14395883 14395883) (.lf 15337455 15914046)) (.spT (.lf 14380118 14380118) (.lf 15329977 15899090))) (.lf 20624235 20624235)) (.spT (.spC (.spT (.lf 14364409 14364409) (.lf 15314963 15884270)) (.spT (.lf 14348755 14348755) (.lf 15300036 15869343))) (.lf 20593044 20593044))) (.spC (.spT (.lf 25613228 25613228) (.lf 27538305 28604862)) (.spT (.lf 25582219 25582219) (.lf 27511439 28577995)))) (.spT (.spC (.spT (.spC (.spT (.lf 14333156 14333156) (.lf 15275962 15856090)) (.spT (.lf 14317611 14317611) (.lf 15268510 15833735))) (.lf 20562102 20562102)) (.spT (.spC (.spT (.lf 14302120 14302120) (.lf 15253672 15817871)) (.spT (.lf 14286684 14286684) (.lf 15238791 15802989))) (.lf 20531407 20531407))) (.spC (.spT (.lf 25551483 25551483) (.lf 27497973 28564032)) (.spT (.lf 25521016 25521016) (.lf 27457771 28523831)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218537077072330190002992447488, 0, true⟩) (by decide +kernel) c4_B0d_sub_111_p0 c4_B0d_sub_111_p1) c4_B0d_sub_111_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218614448324785526270173642752, 0, true⟩) (by decide +kernel) c4_B0d_sub_111_p3 c4_B0d_sub_111_p4) c4_B0d_sub_111_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218691819577240862537354838016, 0, true⟩) (by decide +kernel) c4_B0d_sub_111_p6 c4_B0d_sub_111_p7) c4_B0d_sub_111_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218769190829696198804536033280, 0, true⟩) (by decide +kernel) c4_B0d_sub_111_p9 c4_B0d_sub_111_p10) c4_B0d_sub_111_p11)))

private theorem c4_B0d_sub_112_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218846562082151535071717228544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14271301 14271301) (.lf 15214136 15781961)) (.spT (.lf 14255972 14255972) (.lf 15199250 15767074))) (.lf 20500956 20500956)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_112_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218846562082151535071717228544, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14240696 14240696) (.lf 15197172 15751227)) (.spT (.lf 14225473 14225473) (.lf 15174976 15736429))) (.lf 20470747 20470747)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_112_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25490817 25490817) (.lf 27425999 28491665)) (.spT (.lf 25460883 25460883) (.lf 27399190 28451451))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_112_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218923933334606871338898423808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14210303 14210303) (.lf 15167519 15725928)) (.spT (.lf 14195185 14195185) (.lf 15145366 15703775))) (.lf 20440778 20440778)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_112_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218923933334606871338898423808, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14180119 14180119) (.lf 15130597 15689150)) (.spT (.lf 14165105 14165105) (.lf 15115850 15674403))) (.lf 20411046 20411046)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_112_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25431210 25431210) (.lf 27372485 28429157)) (.spT (.lf 25401797 25401797) (.lf 27345728 28389022))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_112_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219001304587062207606079619072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14150143 14150143) (.lf 15101024 15659072)) (.spT (.lf 14135233 14135233) (.lf 15093661 15644346))) (.lf 20381548 20381548)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_112_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219001304587062207606079619072, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14120373 14120373) (.lf 15078935 15629812)) (.spT (.lf 14105564 14105564) (.lf 15064239 15615115))) (.lf 20352284 20352284)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_112_p8 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25372642 25372642) (.lf 27319023 28361724)) (.spT (.lf 25343740 25343740) (.lf 27292344 28335045))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_112_p9 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219078675839517543873260814336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14090806 14090806) (.lf 15049524 15600918)) (.spT (.lf 14076099 14076099) (.lf 15034849 15586243))) (.lf 20323249 20323249)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_112_p10 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219078675839517543873260814336, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14061442 14061442) (.lf 15020163 15571700)) (.spT (.lf 14046834 14046834) (.lf 15005509 15557046))) (.lf 20294443 20294443)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_112_p11 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25315091 25315091) (.lf 27265717 28308025)) (.spT (.lf 25286692 25286692) (.lf 27239091 28268085))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_112 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14271301 14271301) (.lf 15214136 15781961)) (.spT (.lf 14255972 14255972) (.lf 15199250 15767074))) (.lf 20500956 20500956)) (.spT (.spC (.spT (.lf 14240696 14240696) (.lf 15197172 15751227)) (.spT (.lf 14225473 14225473) (.lf 15174976 15736429))) (.lf 20470747 20470747))) (.spC (.spT (.lf 25490817 25490817) (.lf 27425999 28491665)) (.spT (.lf 25460883 25460883) (.lf 27399190 28451451)))) (.spT (.spC (.spT (.spC (.spT (.lf 14210303 14210303) (.lf 15167519 15725928)) (.spT (.lf 14195185 14195185) (.lf 15145366 15703775))) (.lf 20440778 20440778)) (.spT (.spC (.spT (.lf 14180119 14180119) (.lf 15130597 15689150)) (.spT (.lf 14165105 14165105) (.lf 15115850 15674403))) (.lf 20411046 20411046))) (.spC (.spT (.lf 25431210 25431210) (.lf 27372485 28429157)) (.spT (.lf 25401797 25401797) (.lf 27345728 28389022))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14150143 14150143) (.lf 15101024 15659072)) (.spT (.lf 14135233 14135233) (.lf 15093661 15644346))) (.lf 20381548 20381548)) (.spT (.spC (.spT (.lf 14120373 14120373) (.lf 15078935 15629812)) (.spT (.lf 14105564 14105564) (.lf 15064239 15615115))) (.lf 20352284 20352284))) (.spC (.spT (.lf 25372642 25372642) (.lf 27319023 28361724)) (.spT (.lf 25343740 25343740) (.lf 27292344 28335045)))) (.spT (.spC (.spT (.spC (.spT (.lf 14090806 14090806) (.lf 15049524 15600918)) (.spT (.lf 14076099 14076099) (.lf 15034849 15586243))) (.lf 20323249 20323249)) (.spT (.spC (.spT (.lf 14061442 14061442) (.lf 15020163 15571700)) (.spT (.lf 14046834 14046834) (.lf 15005509 15557046))) (.lf 20294443 20294443))) (.spC (.spT (.lf 25315091 25315091) (.lf 27265717 28308025)) (.spT (.lf 25286692 25286692) (.lf 27239091 28268085)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218846562082151535071717228544, 0, true⟩) (by decide +kernel) c4_B0d_sub_112_p0 c4_B0d_sub_112_p1) c4_B0d_sub_112_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218923933334606871338898423808, 0, true⟩) (by decide +kernel) c4_B0d_sub_112_p3 c4_B0d_sub_112_p4) c4_B0d_sub_112_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219001304587062207606079619072, 0, true⟩) (by decide +kernel) c4_B0d_sub_112_p6 c4_B0d_sub_112_p7) c4_B0d_sub_112_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219078675839517543873260814336, 0, true⟩) (by decide +kernel) c4_B0d_sub_112_p9 c4_B0d_sub_112_p10) c4_B0d_sub_112_p11)))

private theorem c4_B0d_sub_113_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219156047091972880140442009600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14032277 14032277) (.lf 14998320 15539459)) (.spT (.lf 14017768 14017768) (.lf 14976371 15524827))) (.lf 20265863 20265863)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_113_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219156047091972880140442009600, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14003309 14003309) (.lf 14961749 15510337)) (.spT (.lf 13988899 13988899) (.lf 14947138 15488420))) (.lf 20237506 20237506)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_113_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25258540 25258540) (.lf 27212754 28243374)) (.spT (.lf 25230633 25230633) (.lf 27186205 28216825))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_113_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219233418344428216407623204864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13974538 13974538) (.lf 14939861 15481799)) (.spT (.lf 13960225 13960225) (.lf 14917987 15459925))) (.lf 20209372 20209372)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_113_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219233418344428216407623204864, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13945961 13945961) (.lf 14910685 15450515)) (.spT (.lf 13931745 13931745) (.lf 14896124 15428673))) (.lf 20181457 20181457)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_113_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25202969 25202969) (.lf 27146414 28176545)) (.spT (.lf 25175545 25175545) (.lf 27119929 28150060))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_113_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219310789596883552674804400128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13917576 13917576) (.lf 14881595 15419998)) (.spT (.lf 13903455 13903455) (.lf 14874325 15405458))) (.lf 20153759 20153759)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_113_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219310789596883552674804400128, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13889382 13889382) (.lf 14852501 15391097)) (.spT (.lf 13875355 13875355) (.lf 14845245 15376586))) (.lf 20126277 20126277)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_113_p8 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25148359 25148359) (.lf 27100724 28130446)) (.spT (.lf 25121409 25121409) (.lf 27087472 28103942))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_113_p9 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219388160849338888941985595392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13861376 13861376) (.lf 14830790 15366279)) (.spT (.lf 13847443 13847443) (.lf 14816293 15351781))) (.lf 20099009 20099009)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_113_p10 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219388160849338888941985595392, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13833556 13833556) (.lf 14801767 15337435)) (.spT (.lf 13819716 13819716) (.lf 14787298 15322966))) (.lf 20071951 20071951)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_113_p11 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25094693 25094693) (.lf 27053719 28066391)) (.spT (.lf 25068208 25068208) (.lf 27040534 28040022))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_113 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14032277 14032277) (.lf 14998320 15539459)) (.spT (.lf 14017768 14017768) (.lf 14976371 15524827))) (.lf 20265863 20265863)) (.spT (.spC (.spT (.lf 14003309 14003309) (.lf 14961749 15510337)) (.spT (.lf 13988899 13988899) (.lf 14947138 15488420))) (.lf 20237506 20237506))) (.spC (.spT (.lf 25258540 25258540) (.lf 27212754 28243374)) (.spT (.lf 25230633 25230633) (.lf 27186205 28216825)))) (.spT (.spC (.spT (.spC (.spT (.lf 13974538 13974538) (.lf 14939861 15481799)) (.spT (.lf 13960225 13960225) (.lf 14917987 15459925))) (.lf 20209372 20209372)) (.spT (.spC (.spT (.lf 13945961 13945961) (.lf 14910685 15450515)) (.spT (.lf 13931745 13931745) (.lf 14896124 15428673))) (.lf 20181457 20181457))) (.spC (.spT (.lf 25202969 25202969) (.lf 27146414 28176545)) (.spT (.lf 25175545 25175545) (.lf 27119929 28150060))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13917576 13917576) (.lf 14881595 15419998)) (.spT (.lf 13903455 13903455) (.lf 14874325 15405458))) (.lf 20153759 20153759)) (.spT (.spC (.spT (.lf 13889382 13889382) (.lf 14852501 15391097)) (.spT (.lf 13875355 13875355) (.lf 14845245 15376586))) (.lf 20126277 20126277))) (.spC (.spT (.lf 25148359 25148359) (.lf 27100724 28130446)) (.spT (.lf 25121409 25121409) (.lf 27087472 28103942)))) (.spT (.spC (.spT (.spC (.spT (.lf 13861376 13861376) (.lf 14830790 15366279)) (.spT (.lf 13847443 13847443) (.lf 14816293 15351781))) (.lf 20099009 20099009)) (.spT (.spC (.spT (.lf 13833556 13833556) (.lf 14801767 15337435)) (.spT (.lf 13819716 13819716) (.lf 14787298 15322966))) (.lf 20071951 20071951))) (.spC (.spT (.lf 25094693 25094693) (.lf 27053719 28066391)) (.spT (.lf 25068208 25068208) (.lf 27040534 28040022)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219156047091972880140442009600, 0, true⟩) (by decide +kernel) c4_B0d_sub_113_p0 c4_B0d_sub_113_p1) c4_B0d_sub_113_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219233418344428216407623204864, 0, true⟩) (by decide +kernel) c4_B0d_sub_113_p3 c4_B0d_sub_113_p4) c4_B0d_sub_113_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219310789596883552674804400128, 0, true⟩) (by decide +kernel) c4_B0d_sub_113_p6 c4_B0d_sub_113_p7) c4_B0d_sub_113_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219388160849338888941985595392, 0, true⟩) (by decide +kernel) c4_B0d_sub_113_p9 c4_B0d_sub_113_p10) c4_B0d_sub_113_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14791607 14791607) (.lf 15722387 16321829)) (.spT (.lf 14774424 14774424) (.lf 15707078 16306520))) (.lf 21018911 21018911)) (.spT (.spC (.spT (.lf 14757305 14757305) (.lf 15691679 16297732)) (.spT (.lf 14740247 14740247) (.lf 15676400 16274814))) (.lf 20984524 20984524))) (.spC (.spT (.lf 26007633 26007633) (.lf 27922443 29031485)) (.spT (.lf 25973128 25973128) (.lf 27881620 28990663)))) (.spT (.spC (.spT (.spC (.spT (.lf 14723252 14723252) (.lf 15653466 16257780)) (.spT (.lf 14706318 14706318) (.lf 15638209 16234895))) (.lf 20950419 20950419)) (.spT (.spC (.spT (.lf 14689446 14689446) (.lf 15622863 16218515)) (.spT (.lf 14672635 14672635) (.lf 15607636 16203288))) (.lf 20916592 20916592))) (.spC (.spT (.lf 25938932 25938932) (.lf 27854339 28965238)) (.spT (.lf 25905040 25905040) (.lf 27827191 28938089))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14655884 14655884) (.lf 15592417 16188856)) (.spT (.lf 14639194 14639194) (.lf 15577219 16166060))) (.lf 20883042 20883042)) (.spT (.spC (.spT (.lf 14622564 14622564) (.lf 15561903 16150941)) (.spT (.lf 14605993 14605993) (.lf 15546735 16135774))) (.lf 20849764 20849764))) (.spC (.spT (.lf 25871450 25871450) (.lf 27786388 28883124)) (.spT (.lf 25838158 25838158) (.lf 27745785 28856055)))) (.spT (.spC (.spT (.spC (.spT (.lf 14589483 14589483) (.lf 15531613 16118938)) (.spT (.lf 14573031 14573031) (.lf 15508894 16096220))) (.lf 20816757 20816757)) (.spT (.spC (.spT (.lf 14556638 14556638) (.lf 15493630 16081153)) (.spT (.lf 14540304 14540304) (.lf 15478515 16066037))) (.lf 20784017 20784017))) (.spC (.spT (.lf 25805163 25805163) (.lf 27732151 28830739)) (.spT (.lf 25772459 25772459) (.lf 27678145 28776733)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14524028 14524028) (.lf 15470124 16050925)) (.spT (.lf 14507810 14507810) (.lf 15447485 16028286))) (.lf 20751542 20751542)) (.spT (.spC (.spT (.lf 14491650 14491650) (.lf 15432422 16013418)) (.spT (.lf 14475547 14475547) (.lf 15409827 15990823))) (.lf 20719328 20719328))) (.spC (.spT (.lf 25740045 25740045) (.lf 27659620 28749487)) (.spT (.lf 25707918 25707918) (.lf 27632608 28722475)))) (.spT (.spC (.spT (.spC (.spT (.lf 14459501 14459501) (.lf 15402287 15981673)) (.spT (.lf 14443512 14443512) (.lf 15379737 15959122))) (.lf 20687375 20687375)) (.spT (.spC (.spT (.lf 14427579 14427579) (.lf 15372231 15950565)) (.spT (.lf 14411703 14411703) (.lf 15357219 15928047))) (.lf 20655678 20655678))) (.spC (.spT (.lf 25676075 25676075) (.lf 27605597 28683758)) (.spT (.lf 25644512 25644512) (.lf 27578665 28656826))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14395883 14395883) (.lf 15337455 15914046)) (.spT (.lf 14380118 14380118) (.lf 15329977 15899090))) (.lf 20624235 20624235)) (.spT (.spC (.spT (.lf 14364409 14364409) (.lf 15314963 15884270)) (.spT (.lf 14348755 14348755) (.lf 15300036 15869343))) (.lf 20593044 20593044))) (.spC (.spT (.lf 25613228 25613228) (.lf 27538305 28604862)) (.spT (.lf 25582219 25582219) (.lf 27511439 28577995)))) (.spT (.spC (.spT (.spC (.spT (.lf 14333156 14333156) (.lf 15275962 15856090)) (.spT (.lf 14317611 14317611) (.lf 15268510 15833735))) (.lf 20562102 20562102)) (.spT (.spC (.spT (.lf 14302120 14302120) (.lf 15253672 15817871)) (.spT (.lf 14286684 14286684) (.lf 15238791 15802989))) (.lf 20531407 20531407))) (.spC (.spT (.lf 25551483 25551483) (.lf 27497973 28564032)) (.spT (.lf 25521016 25521016) (.lf 27457771 28523831)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14271301 14271301) (.lf 15214136 15781961)) (.spT (.lf 14255972 14255972) (.lf 15199250 15767074))) (.lf 20500956 20500956)) (.spT (.spC (.spT (.lf 14240696 14240696) (.lf 15197172 15751227)) (.spT (.lf 14225473 14225473) (.lf 15174976 15736429))) (.lf 20470747 20470747))) (.spC (.spT (.lf 25490817 25490817) (.lf 27425999 28491665)) (.spT (.lf 25460883 25460883) (.lf 27399190 28451451)))) (.spT (.spC (.spT (.spC (.spT (.lf 14210303 14210303) (.lf 15167519 15725928)) (.spT (.lf 14195185 14195185) (.lf 15145366 15703775))) (.lf 20440778 20440778)) (.spT (.spC (.spT (.lf 14180119 14180119) (.lf 15130597 15689150)) (.spT (.lf 14165105 14165105) (.lf 15115850 15674403))) (.lf 20411046 20411046))) (.spC (.spT (.lf 25431210 25431210) (.lf 27372485 28429157)) (.spT (.lf 25401797 25401797) (.lf 27345728 28389022))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14150143 14150143) (.lf 15101024 15659072)) (.spT (.lf 14135233 14135233) (.lf 15093661 15644346))) (.lf 20381548 20381548)) (.spT (.spC (.spT (.lf 14120373 14120373) (.lf 15078935 15629812)) (.spT (.lf 14105564 14105564) (.lf 15064239 15615115))) (.lf 20352284 20352284))) (.spC (.spT (.lf 25372642 25372642) (.lf 27319023 28361724)) (.spT (.lf 25343740 25343740) (.lf 27292344 28335045)))) (.spT (.spC (.spT (.spC (.spT (.lf 14090806 14090806) (.lf 15049524 15600918)) (.spT (.lf 14076099 14076099) (.lf 15034849 15586243))) (.lf 20323249 20323249)) (.spT (.spC (.spT (.lf 14061442 14061442) (.lf 15020163 15571700)) (.spT (.lf 14046834 14046834) (.lf 15005509 15557046))) (.lf 20294443 20294443))) (.spC (.spT (.lf 25315091 25315091) (.lf 27265717 28308025)) (.spT (.lf 25286692 25286692) (.lf 27239091 28268085)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14032277 14032277) (.lf 14998320 15539459)) (.spT (.lf 14017768 14017768) (.lf 14976371 15524827))) (.lf 20265863 20265863)) (.spT (.spC (.spT (.lf 14003309 14003309) (.lf 14961749 15510337)) (.spT (.lf 13988899 13988899) (.lf 14947138 15488420))) (.lf 20237506 20237506))) (.spC (.spT (.lf 25258540 25258540) (.lf 27212754 28243374)) (.spT (.lf 25230633 25230633) (.lf 27186205 28216825)))) (.spT (.spC (.spT (.spC (.spT (.lf 13974538 13974538) (.lf 14939861 15481799)) (.spT (.lf 13960225 13960225) (.lf 14917987 15459925))) (.lf 20209372 20209372)) (.spT (.spC (.spT (.lf 13945961 13945961) (.lf 14910685 15450515)) (.spT (.lf 13931745 13931745) (.lf 14896124 15428673))) (.lf 20181457 20181457))) (.spC (.spT (.lf 25202969 25202969) (.lf 27146414 28176545)) (.spT (.lf 25175545 25175545) (.lf 27119929 28150060))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13917576 13917576) (.lf 14881595 15419998)) (.spT (.lf 13903455 13903455) (.lf 14874325 15405458))) (.lf 20153759 20153759)) (.spT (.spC (.spT (.lf 13889382 13889382) (.lf 14852501 15391097)) (.spT (.lf 13875355 13875355) (.lf 14845245 15376586))) (.lf 20126277 20126277))) (.spC (.spT (.lf 25148359 25148359) (.lf 27100724 28130446)) (.spT (.lf 25121409 25121409) (.lf 27087472 28103942)))) (.spT (.spC (.spT (.spC (.spT (.lf 13861376 13861376) (.lf 14830790 15366279)) (.spT (.lf 13847443 13847443) (.lf 14816293 15351781))) (.lf 20099009 20099009)) (.spT (.spC (.spT (.lf 13833556 13833556) (.lf 14801767 15337435)) (.spT (.lf 13819716 13819716) (.lf 14787298 15322966))) (.lf 20071951 20071951))) (.spC (.spT (.lf 25094693 25094693) (.lf 27053719 28066391)) (.spT (.lf 25068208 25068208) (.lf 27040534 28040022)))))) = true) :=
  ⟨c4_B0d_sub_110, c4_B0d_sub_111, c4_B0d_sub_112, c4_B0d_sub_113⟩
