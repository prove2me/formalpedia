-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P01_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:48:46.84918+00:00
-- url     : https://prove2.me/submissions/b30b8620-b659-476c-ac53-1ce8655e1c56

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

private theorem c4_B1b_sub_33_p0 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209610368820295768176962043904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10921207 10921207) (.lf 11560879 12674804)) (.spT (.lf 10900905 10900905) (.lf 11538277 12652202))) (.lf 16937931 16937931)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_33_p1 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209610368820295768176962043904, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10880701 10880701) (.lf 11515741 12623574)) (.spT (.lf 10860596 10860596) (.lf 11504473 12612306))) (.lf 16901933 16901933)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_33_p2 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21759441 21759441) (.lf 23010031 25293195)) (.spT (.lf 21726971 21726971) (.lf 22976374 25248319))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_33_p3 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209629711633409602243757342720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10840588 10840588) (.lf 11480260 12585438)) (.spT (.lf 10820677 10820677) (.lf 11469016 12562950))) (.lf 16866318 16866318)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_33_p4 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209629711633409602243757342720, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10800862 10800862) (.lf 11448970 12548031)) (.spT (.lf 10781143 10781143) (.lf 11432224 12525702))) (.lf 16831078 16831078)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_33_p5 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21694875 21694875) (.lf 22945043 25220026)) (.spT (.lf 21663148 21663148) (.lf 22922636 25186416))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_33_p6 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209649054446523436310552641536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10761519 10761519) (.lf 11409903 12503641)) (.spT (.lf 10741988 10741988) (.lf 11398771 12486943))) (.lf 16796210 16796210)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_33_p7 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209649054446523436310552641536, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10722551 10722551) (.lf 11376486 12462838)) (.spT (.lf 10703207 10703207) (.lf 11354267 12440619))) (.lf 16761707 16761707)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_33_p8 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21631784 21631784) (.lf 22900179 25162110)) (.spT (.lf 21600778 21600778) (.lf 22866700 25117470))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_33_p9 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209668397259637270377347940352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10683955 10683955) (.lf 11339349 12423682)) (.spT (.lf 10664795 10664795) (.lf 11322730 12407064))) (.lf 16727564 16727564)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_33_p10 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209668397259637270377347940352, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10645725 10645725) (.lf 11300702 12387816)) (.spT (.lf 10626745 10626745) (.lf 11289655 12365723))) (.lf 16693776 16693776)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_33_p11 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21570125 21570125) (.lf 22846542 25097893)) (.spT (.lf 21539818 21539818) (.lf 22813124 25064475))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_33 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10921207 10921207) (.lf 11560879 12674804)) (.spT (.lf 10900905 10900905) (.lf 11538277 12652202))) (.lf 16937931 16937931)) (.spT (.spC (.spT (.lf 10880701 10880701) (.lf 11515741 12623574)) (.spT (.lf 10860596 10860596) (.lf 11504473 12612306))) (.lf 16901933 16901933))) (.spC (.spT (.lf 21759441 21759441) (.lf 23010031 25293195)) (.spT (.lf 21726971 21726971) (.lf 22976374 25248319)))) (.spT (.spC (.spT (.spC (.spT (.lf 10840588 10840588) (.lf 11480260 12585438)) (.spT (.lf 10820677 10820677) (.lf 11469016 12562950))) (.lf 16866318 16866318)) (.spT (.spC (.spT (.lf 10800862 10800862) (.lf 11448970 12548031)) (.spT (.lf 10781143 10781143) (.lf 11432224 12525702))) (.lf 16831078 16831078))) (.spC (.spT (.lf 21694875 21694875) (.lf 22945043 25220026)) (.spT (.lf 21663148 21663148) (.lf 22922636 25186416))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10761519 10761519) (.lf 11409903 12503641)) (.spT (.lf 10741988 10741988) (.lf 11398771 12486943))) (.lf 16796210 16796210)) (.spT (.spC (.spT (.lf 10722551 10722551) (.lf 11376486 12462838)) (.spT (.lf 10703207 10703207) (.lf 11354267 12440619))) (.lf 16761707 16761707))) (.spC (.spT (.lf 21631784 21631784) (.lf 22900179 25162110)) (.spT (.lf 21600778 21600778) (.lf 22866700 25117470)))) (.spT (.spC (.spT (.spC (.spT (.lf 10683955 10683955) (.lf 11339349 12423682)) (.spT (.lf 10664795 10664795) (.lf 11322730 12407064))) (.lf 16727564 16727564)) (.spT (.spC (.spT (.lf 10645725 10645725) (.lf 11300702 12387816)) (.spT (.lf 10626745 10626745) (.lf 11289655 12365723))) (.lf 16693776 16693776))) (.spC (.spT (.lf 21570125 21570125) (.lf 22846542 25097893)) (.spT (.lf 21539818 21539818) (.lf 22813124 25064475)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209610368820295768176962043904, 0, true⟩) (by decide +kernel) c4_B1b_sub_33_p0 c4_B1b_sub_33_p1) c4_B1b_sub_33_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209629711633409602243757342720, 0, true⟩) (by decide +kernel) c4_B1b_sub_33_p3 c4_B1b_sub_33_p4) c4_B1b_sub_33_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209649054446523436310552641536, 0, true⟩) (by decide +kernel) c4_B1b_sub_33_p6 c4_B1b_sub_33_p7) c4_B1b_sub_33_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209668397259637270377347940352, 0, true⟩) (by decide +kernel) c4_B1b_sub_33_p9 c4_B1b_sub_33_p10) c4_B1b_sub_33_p11)))

private theorem c4_B1b_sub_34_p0 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209687740072751104444143239168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10607855 10607855) (.lf 11269837 12342686)) (.spT (.lf 10589053 10589053) (.lf 11253376 12326225))) (.lf 16660338 16660338)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_34_p1 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209687740072751104444143239168, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10570340 10570340) (.lf 11236876 12304795)) (.spT (.lf 10551715 10551715) (.lf 11220456 12288375))) (.lf 16627245 16627245)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_34_p2 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21509855 21509855) (.lf 22793499 25034238)) (.spT (.lf 21480228 21480228) (.lf 22771251 25000866))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_34_p3 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209707082885864938510938537984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10533176 10533176) (.lf 11198557 12266375)) (.spT (.lf 10514724 10514724) (.lf 11182177 12249995))) (.lf 16594492 16594492)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_34_p4 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209707082885864938510938537984, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10496357 10496357) (.lf 11165757 12227534)) (.spT (.lf 10478076 10478076) (.lf 11149416 12211193))) (.lf 16562074 16562074)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_34_p5 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21450935 21450935) (.lf 22748965 24968139)) (.spT (.lf 21421969 21421969) (.lf 22715706 24934880))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_34_p6 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209726425698978772577733836800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10459879 10459879) (.lf 11136604 12193771)) (.spT (.lf 10441767 10441767) (.lf 11120298 12172031))) (.lf 16529987 16529987)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_34_p7 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209726425698978772577733836800, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10423737 10423737) (.lf 11104006 12156087)) (.spT (.lf 10405791 10405791) (.lf 11082319 12134399))) (.lf 16498225 16498225)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_34_p8 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21393326 21393326) (.lf 22695657 24902526)) (.spT (.lf 21365001 21365001) (.lf 22662444 24880384))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_34_p9 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209745768512092606644529135616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10387927 10387927) (.lf 11064062 12119915)) (.spT (.lf 10370144 10370144) (.lf 11053247 12098284))) (.lf 16466784 16466784)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_34_p10 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209745768512092606644529135616, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10352443 10352443) (.lf 11033360 12077112)) (.spT (.lf 10334822 10334822) (.lf 11017245 12060997))) (.lf 16435660 16435660)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_34_p11 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21336991 21336991) (.lf 22642345 24854371)) (.spT (.lf 21309290 21309290) (.lf 22620233 24821203))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_34 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10607855 10607855) (.lf 11269837 12342686)) (.spT (.lf 10589053 10589053) (.lf 11253376 12326225))) (.lf 16660338 16660338)) (.spT (.spC (.spT (.lf 10570340 10570340) (.lf 11236876 12304795)) (.spT (.lf 10551715 10551715) (.lf 11220456 12288375))) (.lf 16627245 16627245))) (.spC (.spT (.lf 21509855 21509855) (.lf 22793499 25034238)) (.spT (.lf 21480228 21480228) (.lf 22771251 25000866)))) (.spT (.spC (.spT (.spC (.spT (.lf 10533176 10533176) (.lf 11198557 12266375)) (.spT (.lf 10514724 10514724) (.lf 11182177 12249995))) (.lf 16594492 16594492)) (.spT (.spC (.spT (.lf 10496357 10496357) (.lf 11165757 12227534)) (.spT (.lf 10478076 10478076) (.lf 11149416 12211193))) (.lf 16562074 16562074))) (.spC (.spT (.lf 21450935 21450935) (.lf 22748965 24968139)) (.spT (.lf 21421969 21421969) (.lf 22715706 24934880))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10459879 10459879) (.lf 11136604 12193771)) (.spT (.lf 10441767 10441767) (.lf 11120298 12172031))) (.lf 16529987 16529987)) (.spT (.spC (.spT (.lf 10423737 10423737) (.lf 11104006 12156087)) (.spT (.lf 10405791 10405791) (.lf 11082319 12134399))) (.lf 16498225 16498225))) (.spC (.spT (.lf 21393326 21393326) (.lf 22695657 24902526)) (.spT (.lf 21365001 21365001) (.lf 22662444 24880384)))) (.spT (.spC (.spT (.spC (.spT (.lf 10387927 10387927) (.lf 11064062 12119915)) (.spT (.lf 10370144 10370144) (.lf 11053247 12098284))) (.lf 16466784 16466784)) (.spT (.spC (.spT (.lf 10352443 10352443) (.lf 11033360 12077112)) (.spT (.lf 10334822 10334822) (.lf 11017245 12060997))) (.lf 16435660 16435660))) (.spC (.spT (.lf 21336991 21336991) (.lf 22642345 24854371)) (.spT (.lf 21309290 21309290) (.lf 22620233 24821203)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209687740072751104444143239168, 0, true⟩) (by decide +kernel) c4_B1b_sub_34_p0 c4_B1b_sub_34_p1) c4_B1b_sub_34_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209707082885864938510938537984, 0, true⟩) (by decide +kernel) c4_B1b_sub_34_p3 c4_B1b_sub_34_p4) c4_B1b_sub_34_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209726425698978772577733836800, 0, true⟩) (by decide +kernel) c4_B1b_sub_34_p6 c4_B1b_sub_34_p7) c4_B1b_sub_34_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209745768512092606644529135616, 0, true⟩) (by decide +kernel) c4_B1b_sub_34_p9 c4_B1b_sub_34_p10) c4_B1b_sub_34_p11)))

private theorem c4_B1b_sub_35_p0 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209765111325206440711324434432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10317281 10317281) (.lf 11006466 12047556)) (.spT (.lf 10299820 10299820) (.lf 10985032 12026122))) (.lf 16404848 16404848)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_35_p1 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209765111325206440711324434432, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10282438 10282438) (.lf 10974273 12009310)) (.spT (.lf 10265134 10265134) (.lf 10952881 11987918))) (.lf 16374345 16374345)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_35_p2 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21281895 21281895) (.lf 22587133 24795815)) (.spT (.lf 21254800 21254800) (.lf 22565097 24773779))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_35_p3 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209784454138320274778119733248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10247907 10247907) (.lf 10938101 11972649)) (.spT (.lf 10230759 10230759) (.lf 10927481 11951410))) (.lf 16344145 16344145)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_35_p4 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209784454138320274778119733248, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10213687 10213687) (.lf 10916696 11938719)) (.spT (.lf 10196691 10196691) (.lf 10890199 11917522))) (.lf 16314245 16314245)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_35_p5 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21228002 21228002) (.lf 22554025 24738706)) (.spT (.lf 21201497 21201497) (.lf 22532043 24716723))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_35_p6 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209803796951434108844915032064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10179771 10179771) (.lf 10875304 11901160)) (.spT (.lf 10162927 10162927) (.lf 10864725 11885291))) (.lf 16284640 16284640)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_35_p7 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209803796951434108844915032064, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10146157 10146157) (.lf 10848831 11868798)) (.spT (.lf 10129461 10129461) (.lf 10827724 11852968))) (.lf 16255327 16255327)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_35_p8 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21175281 21175281) (.lf 22506472 24695268)) (.spT (.lf 21149349 21149349) (.lf 22484429 24662203))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_35_p9 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209823139764547942911710330880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10112840 10112840) (.lf 10812373 11834949)) (.spT (.lf 10096291 10096291) (.lf 10801845 11813893))) (.lf 16226302 16226302)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_35_p10 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209823139764547942911710330880, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10079815 10079815) (.lf 10791378 11799717)) (.spT (.lf 10063412 10063412) (.lf 10770363 11778702))) (.lf 16197560 16197560)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_35_p11 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21123698 21123698) (.lf 22451579 24630494)) (.spT (.lf 21098324 21098324) (.lf 22451579 24608504))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_35 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10317281 10317281) (.lf 11006466 12047556)) (.spT (.lf 10299820 10299820) (.lf 10985032 12026122))) (.lf 16404848 16404848)) (.spT (.spC (.spT (.lf 10282438 10282438) (.lf 10974273 12009310)) (.spT (.lf 10265134 10265134) (.lf 10952881 11987918))) (.lf 16374345 16374345))) (.spC (.spT (.lf 21281895 21281895) (.lf 22587133 24795815)) (.spT (.lf 21254800 21254800) (.lf 22565097 24773779)))) (.spT (.spC (.spT (.spC (.spT (.lf 10247907 10247907) (.lf 10938101 11972649)) (.spT (.lf 10230759 10230759) (.lf 10927481 11951410))) (.lf 16344145 16344145)) (.spT (.spC (.spT (.lf 10213687 10213687) (.lf 10916696 11938719)) (.spT (.lf 10196691 10196691) (.lf 10890199 11917522))) (.lf 16314245 16314245))) (.spC (.spT (.lf 21228002 21228002) (.lf 22554025 24738706)) (.spT (.lf 21201497 21201497) (.lf 22532043 24716723))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10179771 10179771) (.lf 10875304 11901160)) (.spT (.lf 10162927 10162927) (.lf 10864725 11885291))) (.lf 16284640 16284640)) (.spT (.spC (.spT (.lf 10146157 10146157) (.lf 10848831 11868798)) (.spT (.lf 10129461 10129461) (.lf 10827724 11852968))) (.lf 16255327 16255327))) (.spC (.spT (.lf 21175281 21175281) (.lf 22506472 24695268)) (.spT (.lf 21149349 21149349) (.lf 22484429 24662203)))) (.spT (.spC (.spT (.spC (.spT (.lf 10112840 10112840) (.lf 10812373 11834949)) (.spT (.lf 10096291 10096291) (.lf 10801845 11813893))) (.lf 16226302 16226302)) (.spT (.spC (.spT (.lf 10079815 10079815) (.lf 10791378 11799717)) (.spT (.lf 10063412 10063412) (.lf 10770363 11778702))) (.lf 16197560 16197560))) (.spC (.spT (.lf 21123698 21123698) (.lf 22451579 24630494)) (.spT (.lf 21098324 21098324) (.lf 22451579 24608504)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209765111325206440711324434432, 0, true⟩) (by decide +kernel) c4_B1b_sub_35_p0 c4_B1b_sub_35_p1) c4_B1b_sub_35_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209784454138320274778119733248, 0, true⟩) (by decide +kernel) c4_B1b_sub_35_p3 c4_B1b_sub_35_p4) c4_B1b_sub_35_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209803796951434108844915032064, 0, true⟩) (by decide +kernel) c4_B1b_sub_35_p6 c4_B1b_sub_35_p7) c4_B1b_sub_35_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209823139764547942911710330880, 0, true⟩) (by decide +kernel) c4_B1b_sub_35_p9 c4_B1b_sub_35_p10) c4_B1b_sub_35_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10921207 10921207) (.lf 11560879 12674804)) (.spT (.lf 10900905 10900905) (.lf 11538277 12652202))) (.lf 16937931 16937931)) (.spT (.spC (.spT (.lf 10880701 10880701) (.lf 11515741 12623574)) (.spT (.lf 10860596 10860596) (.lf 11504473 12612306))) (.lf 16901933 16901933))) (.spC (.spT (.lf 21759441 21759441) (.lf 23010031 25293195)) (.spT (.lf 21726971 21726971) (.lf 22976374 25248319)))) (.spT (.spC (.spT (.spC (.spT (.lf 10840588 10840588) (.lf 11480260 12585438)) (.spT (.lf 10820677 10820677) (.lf 11469016 12562950))) (.lf 16866318 16866318)) (.spT (.spC (.spT (.lf 10800862 10800862) (.lf 11448970 12548031)) (.spT (.lf 10781143 10781143) (.lf 11432224 12525702))) (.lf 16831078 16831078))) (.spC (.spT (.lf 21694875 21694875) (.lf 22945043 25220026)) (.spT (.lf 21663148 21663148) (.lf 22922636 25186416))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10761519 10761519) (.lf 11409903 12503641)) (.spT (.lf 10741988 10741988) (.lf 11398771 12486943))) (.lf 16796210 16796210)) (.spT (.spC (.spT (.lf 10722551 10722551) (.lf 11376486 12462838)) (.spT (.lf 10703207 10703207) (.lf 11354267 12440619))) (.lf 16761707 16761707))) (.spC (.spT (.lf 21631784 21631784) (.lf 22900179 25162110)) (.spT (.lf 21600778 21600778) (.lf 22866700 25117470)))) (.spT (.spC (.spT (.spC (.spT (.lf 10683955 10683955) (.lf 11339349 12423682)) (.spT (.lf 10664795 10664795) (.lf 11322730 12407064))) (.lf 16727564 16727564)) (.spT (.spC (.spT (.lf 10645725 10645725) (.lf 11300702 12387816)) (.spT (.lf 10626745 10626745) (.lf 11289655 12365723))) (.lf 16693776 16693776))) (.spC (.spT (.lf 21570125 21570125) (.lf 22846542 25097893)) (.spT (.lf 21539818 21539818) (.lf 22813124 25064475)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10607855 10607855) (.lf 11269837 12342686)) (.spT (.lf 10589053 10589053) (.lf 11253376 12326225))) (.lf 16660338 16660338)) (.spT (.spC (.spT (.lf 10570340 10570340) (.lf 11236876 12304795)) (.spT (.lf 10551715 10551715) (.lf 11220456 12288375))) (.lf 16627245 16627245))) (.spC (.spT (.lf 21509855 21509855) (.lf 22793499 25034238)) (.spT (.lf 21480228 21480228) (.lf 22771251 25000866)))) (.spT (.spC (.spT (.spC (.spT (.lf 10533176 10533176) (.lf 11198557 12266375)) (.spT (.lf 10514724 10514724) (.lf 11182177 12249995))) (.lf 16594492 16594492)) (.spT (.spC (.spT (.lf 10496357 10496357) (.lf 11165757 12227534)) (.spT (.lf 10478076 10478076) (.lf 11149416 12211193))) (.lf 16562074 16562074))) (.spC (.spT (.lf 21450935 21450935) (.lf 22748965 24968139)) (.spT (.lf 21421969 21421969) (.lf 22715706 24934880))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10459879 10459879) (.lf 11136604 12193771)) (.spT (.lf 10441767 10441767) (.lf 11120298 12172031))) (.lf 16529987 16529987)) (.spT (.spC (.spT (.lf 10423737 10423737) (.lf 11104006 12156087)) (.spT (.lf 10405791 10405791) (.lf 11082319 12134399))) (.lf 16498225 16498225))) (.spC (.spT (.lf 21393326 21393326) (.lf 22695657 24902526)) (.spT (.lf 21365001 21365001) (.lf 22662444 24880384)))) (.spT (.spC (.spT (.spC (.spT (.lf 10387927 10387927) (.lf 11064062 12119915)) (.spT (.lf 10370144 10370144) (.lf 11053247 12098284))) (.lf 16466784 16466784)) (.spT (.spC (.spT (.lf 10352443 10352443) (.lf 11033360 12077112)) (.spT (.lf 10334822 10334822) (.lf 11017245 12060997))) (.lf 16435660 16435660))) (.spC (.spT (.lf 21336991 21336991) (.lf 22642345 24854371)) (.spT (.lf 21309290 21309290) (.lf 22620233 24821203)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10317281 10317281) (.lf 11006466 12047556)) (.spT (.lf 10299820 10299820) (.lf 10985032 12026122))) (.lf 16404848 16404848)) (.spT (.spC (.spT (.lf 10282438 10282438) (.lf 10974273 12009310)) (.spT (.lf 10265134 10265134) (.lf 10952881 11987918))) (.lf 16374345 16374345))) (.spC (.spT (.lf 21281895 21281895) (.lf 22587133 24795815)) (.spT (.lf 21254800 21254800) (.lf 22565097 24773779)))) (.spT (.spC (.spT (.spC (.spT (.lf 10247907 10247907) (.lf 10938101 11972649)) (.spT (.lf 10230759 10230759) (.lf 10927481 11951410))) (.lf 16344145 16344145)) (.spT (.spC (.spT (.lf 10213687 10213687) (.lf 10916696 11938719)) (.spT (.lf 10196691 10196691) (.lf 10890199 11917522))) (.lf 16314245 16314245))) (.spC (.spT (.lf 21228002 21228002) (.lf 22554025 24738706)) (.spT (.lf 21201497 21201497) (.lf 22532043 24716723))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10179771 10179771) (.lf 10875304 11901160)) (.spT (.lf 10162927 10162927) (.lf 10864725 11885291))) (.lf 16284640 16284640)) (.spT (.spC (.spT (.lf 10146157 10146157) (.lf 10848831 11868798)) (.spT (.lf 10129461 10129461) (.lf 10827724 11852968))) (.lf 16255327 16255327))) (.spC (.spT (.lf 21175281 21175281) (.lf 22506472 24695268)) (.spT (.lf 21149349 21149349) (.lf 22484429 24662203)))) (.spT (.spC (.spT (.spC (.spT (.lf 10112840 10112840) (.lf 10812373 11834949)) (.spT (.lf 10096291 10096291) (.lf 10801845 11813893))) (.lf 16226302 16226302)) (.spT (.spC (.spT (.lf 10079815 10079815) (.lf 10791378 11799717)) (.spT (.lf 10063412 10063412) (.lf 10770363 11778702))) (.lf 16197560 16197560))) (.spC (.spT (.lf 21123698 21123698) (.lf 22451579 24630494)) (.spT (.lf 21098324 21098324) (.lf 22451579 24608504)))))) = true) :=
  ⟨c4_B1b_sub_33, c4_B1b_sub_34, c4_B1b_sub_35⟩
