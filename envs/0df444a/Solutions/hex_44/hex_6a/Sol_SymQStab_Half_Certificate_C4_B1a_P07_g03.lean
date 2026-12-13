-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P07_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:37:21.35676+00:00
-- url     : https://prove2.me/submissions/312fbaac-6e5b-4404-a9d7-36624fab859b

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

private theorem c4_B1a_sub_131_p0 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225074947904806104579803447296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14267327 14267327) (.lf 15263630 15831819)) (.spT (.lf 14251340 14251340) (.lf 15248666 15816854))) (.lf 20828020 20828020)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_131_p1 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225074947904806104579803447296, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14235433 14235433) (.lf 15233789 15802162)) (.spT (.lf 14219605 14219605) (.lf 15218854 15787227))) (.lf 20802267 20802267)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_131_p2 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26082978 26082978) (.lf 28114230 29187882)) (.spT (.lf 26062074 26062074) (.lf 28100522 29160467))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_131_p3 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225229690409716777114165837824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14203857 14203857) (.lf 15216561 15770594)) (.spT (.lf 14188187 14188187) (.lf 15186725 15740758))) (.lf 20776873 20776873)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_131_p4 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225229690409716777114165837824, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14172595 14172595) (.lf 15179440 15739874)) (.spT (.lf 14157080 14157080) (.lf 15164544 15724978))) (.lf 20751832 20751832)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_131_p5 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26041562 26041562) (.lf 28080397 29146288)) (.spT (.lf 26021436 26021436) (.lf 28066672 29118838))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_131_p6 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225384432914627449648528228352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14141643 14141643) (.lf 15147565 15703182)) (.spT (.lf 14126282 14126282) (.lf 15140162 15688375))) (.lf 20727142 20727142)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_131_p7 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225384432914627449648528228352, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14110998 14110998) (.lf 15118002 15665069)) (.spT (.lf 14095789 14095789) (.lf 15118002 15665069))) (.lf 20702797 20702797)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_131_p8 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26001693 26001693) (.lf 28053021 29109979)) (.spT (.lf 25982327 25982327) (.lf 28039317 29082570))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_131_p9 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225539175419538122182890618880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14080656 14080656) (.lf 15100453 15643386)) (.spT (.lf 14065598 14065598) (.lf 15085750 15628683))) (.lf 20678794 20678794)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_131_p10 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225539175419538122182890618880, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14050614 14050614) (.lf 15063673 15612808)) (.spT (.lf 14035704 14035704) (.lf 15056332 15598126))) (.lf 20655130 20655130)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_131_p11 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25963336 25963336) (.lf 28025639 29068490)) (.spT (.lf 25944715 25944715) (.lf 28011961 29041135))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_131 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14267327 14267327) (.lf 15263630 15831819)) (.spT (.lf 14251340 14251340) (.lf 15248666 15816854))) (.lf 20828020 20828020)) (.spT (.spC (.spT (.lf 14235433 14235433) (.lf 15233789 15802162)) (.spT (.lf 14219605 14219605) (.lf 15218854 15787227))) (.lf 20802267 20802267))) (.spC (.spT (.lf 26082978 26082978) (.lf 28114230 29187882)) (.spT (.lf 26062074 26062074) (.lf 28100522 29160467)))) (.spT (.spC (.spT (.spC (.spT (.lf 14203857 14203857) (.lf 15216561 15770594)) (.spT (.lf 14188187 14188187) (.lf 15186725 15740758))) (.lf 20776873 20776873)) (.spT (.spC (.spT (.lf 14172595 14172595) (.lf 15179440 15739874)) (.spT (.lf 14157080 14157080) (.lf 15164544 15724978))) (.lf 20751832 20751832))) (.spC (.spT (.lf 26041562 26041562) (.lf 28080397 29146288)) (.spT (.lf 26021436 26021436) (.lf 28066672 29118838))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14141643 14141643) (.lf 15147565 15703182)) (.spT (.lf 14126282 14126282) (.lf 15140162 15688375))) (.lf 20727142 20727142)) (.spT (.spC (.spT (.lf 14110998 14110998) (.lf 15118002 15665069)) (.spT (.lf 14095789 14095789) (.lf 15118002 15665069))) (.lf 20702797 20702797))) (.spC (.spT (.lf 26001693 26001693) (.lf 28053021 29109979)) (.spT (.lf 25982327 25982327) (.lf 28039317 29082570)))) (.spT (.spC (.spT (.spC (.spT (.lf 14080656 14080656) (.lf 15100453 15643386)) (.spT (.lf 14065598 14065598) (.lf 15085750 15628683))) (.lf 20678794 20678794)) (.spT (.spC (.spT (.lf 14050614 14050614) (.lf 15063673 15612808)) (.spT (.lf 14035704 14035704) (.lf 15056332 15598126))) (.lf 20655130 20655130))) (.spC (.spT (.lf 25963336 25963336) (.lf 28025639 29068490)) (.spT (.lf 25944715 25944715) (.lf 28011961 29041135)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225074947904806104579803447296, 0, true⟩) (by decide +kernel) c4_B1a_sub_131_p0 c4_B1a_sub_131_p1) c4_B1a_sub_131_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225229690409716777114165837824, 0, true⟩) (by decide +kernel) c4_B1a_sub_131_p3 c4_B1a_sub_131_p4) c4_B1a_sub_131_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225384432914627449648528228352, 0, true⟩) (by decide +kernel) c4_B1a_sub_131_p6 c4_B1a_sub_131_p7) c4_B1a_sub_131_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225539175419538122182890618880, 0, true⟩) (by decide +kernel) c4_B1a_sub_131_p9 c4_B1a_sub_131_p10) c4_B1a_sub_131_p11)))

private theorem c4_B1a_sub_132_p0 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225693917924448794717253009408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14020867 14020867) (.lf 15041614 15581257)) (.spT (.lf 14006104 14006104) (.lf 15034280 15566589))) (.lf 20631800 20631800)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_132_p1 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225693917924448794717253009408, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13991413 13991413) (.lf 15019555 15552056)) (.spT (.lf 13976795 13976795) (.lf 15004916 15537417))) (.lf 20608801 20608801)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_132_p2 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25926459 25926459) (.lf 27998230 29029628)) (.spT (.lf 25908566 25908566) (.lf 27970914 29002313))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_132_p3 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225848660429359467251615399936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13962248 13962248) (.lf 14990288 15520646)) (.spT (.lf 13947773 13947773) (.lf 14975664 15506021))) (.lf 20586129 20586129)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_132_p4 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225848660429359467251615399936, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13933369 13933369) (.lf 14968298 15490199)) (.spT (.lf 13919035 13919035) (.lf 14953694 15475596))) (.lf 20563780 20563780)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_132_p5 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25891031 25891031) (.lf 27984532 29004506)) (.spT (.lf 25873850 25873850) (.lf 27957257 28977230))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_132_p6 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13904772 13904772) (.lf 14939145 15461517)) (.spT (.lf 13890578 13890578) (.lf 14924556 15446928))) (.lf 20541752 20541752)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_132_p7 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13876454 13876454) (.lf 14909910 15432473)) (.spT (.lf 13862399 13862399) (.lf 14895349 15417912))) (.lf 20520039 20520039)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_132_p8 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25857020 25857020) (.lf 27957170 28956625)) (.spT (.lf 25840537 25840537) (.lf 27929948 28929403))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_132_p9 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13848412 13848412) (.lf 14887631 15408084)) (.spT (.lf 13834494 13834494) (.lf 14873120 15393573))) (.lf 20498641 20498641)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_132_p10 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13820643 13820643) (.lf 14863709 15377858)) (.spT (.lf 13806860 13806860) (.lf 14856444 15363329))) (.lf 20477551 20477551)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_132_p11 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25824397 25824397) (.lf 27929868 28918046)) (.spT (.lf 25808598 25808598) (.lf 27929868 28918046))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_132 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14020867 14020867) (.lf 15041614 15581257)) (.spT (.lf 14006104 14006104) (.lf 15034280 15566589))) (.lf 20631800 20631800)) (.spT (.spC (.spT (.lf 13991413 13991413) (.lf 15019555 15552056)) (.spT (.lf 13976795 13976795) (.lf 15004916 15537417))) (.lf 20608801 20608801))) (.spC (.spT (.lf 25926459 25926459) (.lf 27998230 29029628)) (.spT (.lf 25908566 25908566) (.lf 27970914 29002313)))) (.spT (.spC (.spT (.spC (.spT (.lf 13962248 13962248) (.lf 14990288 15520646)) (.spT (.lf 13947773 13947773) (.lf 14975664 15506021))) (.lf 20586129 20586129)) (.spT (.spC (.spT (.lf 13933369 13933369) (.lf 14968298 15490199)) (.spT (.lf 13919035 13919035) (.lf 14953694 15475596))) (.lf 20563780 20563780))) (.spC (.spT (.lf 25891031 25891031) (.lf 27984532 29004506)) (.spT (.lf 25873850 25873850) (.lf 27957257 28977230))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13904772 13904772) (.lf 14939145 15461517)) (.spT (.lf 13890578 13890578) (.lf 14924556 15446928))) (.lf 20541752 20541752)) (.spT (.spC (.spT (.lf 13876454 13876454) (.lf 14909910 15432473)) (.spT (.lf 13862399 13862399) (.lf 14895349 15417912))) (.lf 20520039 20520039))) (.spC (.spT (.lf 25857020 25857020) (.lf 27957170 28956625)) (.spT (.lf 25840537 25840537) (.lf 27929948 28929403)))) (.spT (.spC (.spT (.spC (.spT (.lf 13848412 13848412) (.lf 14887631 15408084)) (.spT (.lf 13834494 13834494) (.lf 14873120 15393573))) (.lf 20498641 20498641)) (.spT (.spC (.spT (.lf 13820643 13820643) (.lf 14863709 15377858)) (.spT (.lf 13806860 13806860) (.lf 14856444 15363329))) (.lf 20477551 20477551))) (.spC (.spT (.lf 25824397 25824397) (.lf 27929868 28918046)) (.spT (.lf 25808598 25808598) (.lf 27929868 28918046)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225693917924448794717253009408, 0, true⟩) (by decide +kernel) c4_B1a_sub_132_p0 c4_B1a_sub_132_p1) c4_B1a_sub_132_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225848660429359467251615399936, 0, true⟩) (by decide +kernel) c4_B1a_sub_132_p3 c4_B1a_sub_132_p4) c4_B1a_sub_132_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩) (by decide +kernel) c4_B1a_sub_132_p6 c4_B1a_sub_132_p7) c4_B1a_sub_132_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩) (by decide +kernel) c4_B1a_sub_132_p9 c4_B1a_sub_132_p10) c4_B1a_sub_132_p11)))

private theorem c4_B1a_sub_133_p0 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13793144 13793144) (.lf 14837051 15356274)) (.spT (.lf 13779495 13779495) (.lf 14829814 15341799))) (.lf 20456769 20456769)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_133_p1 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13765912 13765912) (.lf 14817343 15318857)) (.spT (.lf 13752395 13752395) (.lf 14802915 15311644))) (.lf 20436290 20436290)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_133_p2 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25793135 25793135) (.lf 27910057 28893410)) (.spT (.lf 25778005 25778005) (.lf 27896436 28879789))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_133_p3 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13738943 13738943) (.lf 14793654 15300883)) (.spT (.lf 13725557 13725557) (.lf 14779207 15286436))) (.lf 20416110 20416110)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_133_p4 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13712236 13712236) (.lf 14764760 15272068)) (.spT (.lf 13698979 13698979) (.lf 14750327 15257635))) (.lf 20396228 20396228)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_133_p5 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25763205 25763205) (.lf 27882828 28868543)) (.spT (.lf 25748731 25748731) (.lf 27882828 28854935))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_133_p6 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13685786 13685786) (.lf 14742075 15240686)) (.spT (.lf 13672657 13672657) (.lf 14734884 15233495))) (.lf 20376640 20376640)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_133_p7 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13659591 13659591) (.lf 14718521 15219356)) (.spT (.lf 13646589 13646589) (.lf 14711327 15204968))) (.lf 20357342 20357342)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_133_p8 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25734581 25734581) (.lf 27875873 28834032)) (.spT (.lf 25720751 25720751) (.lf 27862248 28820408))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_133_p9 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13633649 13633649) (.lf 14699033 15197519)) (.spT (.lf 13620771 13620771) (.lf 14684692 15176008))) (.lf 20338333 20338333)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_133_p10 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13607956 13607956) (.lf 14677543 15167672)) (.spT (.lf 13595202 13595202) (.lf 14663216 15153345))) (.lf 20319609 20319609)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_133_p11 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25707238 25707238) (.lf 27845369 28805913)) (.spT (.lf 25694038 25694038) (.lf 27845369 28805913))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_133 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13793144 13793144) (.lf 14837051 15356274)) (.spT (.lf 13779495 13779495) (.lf 14829814 15341799))) (.lf 20456769 20456769)) (.spT (.spC (.spT (.lf 13765912 13765912) (.lf 14817343 15318857)) (.spT (.lf 13752395 13752395) (.lf 14802915 15311644))) (.lf 20436290 20436290))) (.spC (.spT (.lf 25793135 25793135) (.lf 27910057 28893410)) (.spT (.lf 25778005 25778005) (.lf 27896436 28879789)))) (.spT (.spC (.spT (.spC (.spT (.lf 13738943 13738943) (.lf 14793654 15300883)) (.spT (.lf 13725557 13725557) (.lf 14779207 15286436))) (.lf 20416110 20416110)) (.spT (.spC (.spT (.lf 13712236 13712236) (.lf 14764760 15272068)) (.spT (.lf 13698979 13698979) (.lf 14750327 15257635))) (.lf 20396228 20396228))) (.spC (.spT (.lf 25763205 25763205) (.lf 27882828 28868543)) (.spT (.lf 25748731 25748731) (.lf 27882828 28854935))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13685786 13685786) (.lf 14742075 15240686)) (.spT (.lf 13672657 13672657) (.lf 14734884 15233495))) (.lf 20376640 20376640)) (.spT (.spC (.spT (.lf 13659591 13659591) (.lf 14718521 15219356)) (.spT (.lf 13646589 13646589) (.lf 14711327 15204968))) (.lf 20357342 20357342))) (.spC (.spT (.lf 25734581 25734581) (.lf 27875873 28834032)) (.spT (.lf 25720751 25720751) (.lf 27862248 28820408)))) (.spT (.spC (.spT (.spC (.spT (.lf 13633649 13633649) (.lf 14699033 15197519)) (.spT (.lf 13620771 13620771) (.lf 14684692 15176008))) (.lf 20338333 20338333)) (.spT (.spC (.spT (.lf 13607956 13607956) (.lf 14677543 15167672)) (.spT (.lf 13595202 13595202) (.lf 14663216 15153345))) (.lf 20319609 20319609))) (.spC (.spT (.lf 25707238 25707238) (.lf 27845369 28805913)) (.spT (.lf 25694038 25694038) (.lf 27845369 28805913)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩) (by decide +kernel) c4_B1a_sub_133_p0 c4_B1a_sub_133_p1) c4_B1a_sub_133_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩) (by decide +kernel) c4_B1a_sub_133_p3 c4_B1a_sub_133_p4) c4_B1a_sub_133_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩) (by decide +kernel) c4_B1a_sub_133_p6 c4_B1a_sub_133_p7) c4_B1a_sub_133_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩) (by decide +kernel) c4_B1a_sub_133_p9 c4_B1a_sub_133_p10) c4_B1a_sub_133_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14267327 14267327) (.lf 15263630 15831819)) (.spT (.lf 14251340 14251340) (.lf 15248666 15816854))) (.lf 20828020 20828020)) (.spT (.spC (.spT (.lf 14235433 14235433) (.lf 15233789 15802162)) (.spT (.lf 14219605 14219605) (.lf 15218854 15787227))) (.lf 20802267 20802267))) (.spC (.spT (.lf 26082978 26082978) (.lf 28114230 29187882)) (.spT (.lf 26062074 26062074) (.lf 28100522 29160467)))) (.spT (.spC (.spT (.spC (.spT (.lf 14203857 14203857) (.lf 15216561 15770594)) (.spT (.lf 14188187 14188187) (.lf 15186725 15740758))) (.lf 20776873 20776873)) (.spT (.spC (.spT (.lf 14172595 14172595) (.lf 15179440 15739874)) (.spT (.lf 14157080 14157080) (.lf 15164544 15724978))) (.lf 20751832 20751832))) (.spC (.spT (.lf 26041562 26041562) (.lf 28080397 29146288)) (.spT (.lf 26021436 26021436) (.lf 28066672 29118838))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14141643 14141643) (.lf 15147565 15703182)) (.spT (.lf 14126282 14126282) (.lf 15140162 15688375))) (.lf 20727142 20727142)) (.spT (.spC (.spT (.lf 14110998 14110998) (.lf 15118002 15665069)) (.spT (.lf 14095789 14095789) (.lf 15118002 15665069))) (.lf 20702797 20702797))) (.spC (.spT (.lf 26001693 26001693) (.lf 28053021 29109979)) (.spT (.lf 25982327 25982327) (.lf 28039317 29082570)))) (.spT (.spC (.spT (.spC (.spT (.lf 14080656 14080656) (.lf 15100453 15643386)) (.spT (.lf 14065598 14065598) (.lf 15085750 15628683))) (.lf 20678794 20678794)) (.spT (.spC (.spT (.lf 14050614 14050614) (.lf 15063673 15612808)) (.spT (.lf 14035704 14035704) (.lf 15056332 15598126))) (.lf 20655130 20655130))) (.spC (.spT (.lf 25963336 25963336) (.lf 28025639 29068490)) (.spT (.lf 25944715 25944715) (.lf 28011961 29041135)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14020867 14020867) (.lf 15041614 15581257)) (.spT (.lf 14006104 14006104) (.lf 15034280 15566589))) (.lf 20631800 20631800)) (.spT (.spC (.spT (.lf 13991413 13991413) (.lf 15019555 15552056)) (.spT (.lf 13976795 13976795) (.lf 15004916 15537417))) (.lf 20608801 20608801))) (.spC (.spT (.lf 25926459 25926459) (.lf 27998230 29029628)) (.spT (.lf 25908566 25908566) (.lf 27970914 29002313)))) (.spT (.spC (.spT (.spC (.spT (.lf 13962248 13962248) (.lf 14990288 15520646)) (.spT (.lf 13947773 13947773) (.lf 14975664 15506021))) (.lf 20586129 20586129)) (.spT (.spC (.spT (.lf 13933369 13933369) (.lf 14968298 15490199)) (.spT (.lf 13919035 13919035) (.lf 14953694 15475596))) (.lf 20563780 20563780))) (.spC (.spT (.lf 25891031 25891031) (.lf 27984532 29004506)) (.spT (.lf 25873850 25873850) (.lf 27957257 28977230))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13904772 13904772) (.lf 14939145 15461517)) (.spT (.lf 13890578 13890578) (.lf 14924556 15446928))) (.lf 20541752 20541752)) (.spT (.spC (.spT (.lf 13876454 13876454) (.lf 14909910 15432473)) (.spT (.lf 13862399 13862399) (.lf 14895349 15417912))) (.lf 20520039 20520039))) (.spC (.spT (.lf 25857020 25857020) (.lf 27957170 28956625)) (.spT (.lf 25840537 25840537) (.lf 27929948 28929403)))) (.spT (.spC (.spT (.spC (.spT (.lf 13848412 13848412) (.lf 14887631 15408084)) (.spT (.lf 13834494 13834494) (.lf 14873120 15393573))) (.lf 20498641 20498641)) (.spT (.spC (.spT (.lf 13820643 13820643) (.lf 14863709 15377858)) (.spT (.lf 13806860 13806860) (.lf 14856444 15363329))) (.lf 20477551 20477551))) (.spC (.spT (.lf 25824397 25824397) (.lf 27929868 28918046)) (.spT (.lf 25808598 25808598) (.lf 27929868 28918046)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13793144 13793144) (.lf 14837051 15356274)) (.spT (.lf 13779495 13779495) (.lf 14829814 15341799))) (.lf 20456769 20456769)) (.spT (.spC (.spT (.lf 13765912 13765912) (.lf 14817343 15318857)) (.spT (.lf 13752395 13752395) (.lf 14802915 15311644))) (.lf 20436290 20436290))) (.spC (.spT (.lf 25793135 25793135) (.lf 27910057 28893410)) (.spT (.lf 25778005 25778005) (.lf 27896436 28879789)))) (.spT (.spC (.spT (.spC (.spT (.lf 13738943 13738943) (.lf 14793654 15300883)) (.spT (.lf 13725557 13725557) (.lf 14779207 15286436))) (.lf 20416110 20416110)) (.spT (.spC (.spT (.lf 13712236 13712236) (.lf 14764760 15272068)) (.spT (.lf 13698979 13698979) (.lf 14750327 15257635))) (.lf 20396228 20396228))) (.spC (.spT (.lf 25763205 25763205) (.lf 27882828 28868543)) (.spT (.lf 25748731 25748731) (.lf 27882828 28854935))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13685786 13685786) (.lf 14742075 15240686)) (.spT (.lf 13672657 13672657) (.lf 14734884 15233495))) (.lf 20376640 20376640)) (.spT (.spC (.spT (.lf 13659591 13659591) (.lf 14718521 15219356)) (.spT (.lf 13646589 13646589) (.lf 14711327 15204968))) (.lf 20357342 20357342))) (.spC (.spT (.lf 25734581 25734581) (.lf 27875873 28834032)) (.spT (.lf 25720751 25720751) (.lf 27862248 28820408)))) (.spT (.spC (.spT (.spC (.spT (.lf 13633649 13633649) (.lf 14699033 15197519)) (.spT (.lf 13620771 13620771) (.lf 14684692 15176008))) (.lf 20338333 20338333)) (.spT (.spC (.spT (.lf 13607956 13607956) (.lf 14677543 15167672)) (.spT (.lf 13595202 13595202) (.lf 14663216 15153345))) (.lf 20319609 20319609))) (.spC (.spT (.lf 25707238 25707238) (.lf 27845369 28805913)) (.spT (.lf 25694038 25694038) (.lf 27845369 28805913)))))) = true) :=
  ⟨c4_B1a_sub_131, c4_B1a_sub_132, c4_B1a_sub_133⟩
