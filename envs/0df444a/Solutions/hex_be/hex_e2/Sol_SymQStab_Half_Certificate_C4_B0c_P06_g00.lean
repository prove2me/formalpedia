-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P06_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:32:55.968859+00:00
-- url     : https://prove2.me/submissions/f8255340-dbca-4571-83fb-fff0166272e1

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

private theorem c4_B0c_sub_95_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10970153 10970153) (.lf 13496509 13496509)) (.spT (.lf 10952793 10952793) (.lf 13478482 13478482))) (.spC (.spT (.lf 16022865 16022865) (.lf 17018612 17538849)) (.spT (.lf 16004171 16004171) (.lf 17002000 17522237)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_95_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10935515 10935515) (.lf 13460544 13460544)) (.spT (.lf 10918318 10918318) (.lf 13442694 13442694))) (.spC (.spT (.lf 15985573 15985573) (.lf 16985340 17513716)) (.spT (.lf 15967070 15967070) (.lf 16960471 17480558)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_95_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22328561 22328561) (.lf 27380604 27380604)) (.spT (.lf 22288064 22288064) (.lf 27337468 27337468))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_95_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10901201 10901201) (.lf 13424931 13424931)) (.spT (.lf 10884164 10884164) (.lf 13407256 13407256))) (.spC (.spT (.lf 15948662 15948662) (.lf 16943957 17466429)) (.spT (.lf 15930347 15930347) (.lf 16919161 17441633)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_95_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10867207 10867207) (.lf 13389666 13389666)) (.spT (.lf 10850328 10850328) (.lf 13372162 13372162))) (.spC (.spT (.lf 15912126 15912126) (.lf 16902509 17424794)) (.spT (.lf 15893997 15893997) (.lf 16886019 17408304)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_95_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22248018 22248018) (.lf 27294838 27294838)) (.spT (.lf 22208415 22208415) (.lf 27252707 27252707))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_95_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10833528 10833528) (.lf 13354744 13354744)) (.spT (.lf 10816805 10816805) (.lf 13337410 13337410))) (.spC (.spT (.lf 15875960 15875960) (.lf 16866658 17381467)) (.spT (.lf 15858014 15858014) (.lf 16850203 17373240)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_95_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10800159 10800159) (.lf 13320159 13320159)) (.spT (.lf 10783590 10783590) (.lf 13302992 13302992))) (.spC (.spT (.lf 15840159 15840159) (.lf 16841895 17356527)) (.spT (.lf 15822394 15822394) (.lf 16809064 17331904)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_95_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22169250 22169250) (.lf 27211069 27211069)) (.spT (.lf 22130516 22130516) (.lf 27169917 27169917))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_95_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10767098 10767098) (.lf 13285908 13285908)) (.spT (.lf 10750680 10750680) (.lf 13268906 13268906))) (.spC (.spT (.lf 15804719 15804719) (.lf 16796193 17320783)) (.spT (.lf 15787133 15787133) (.lf 16779759 17304349)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_95_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10734339 10734339) (.lf 13251986 13251986)) (.spT (.lf 10718071 10718071) (.lf 13235147 13235147))) (.spC (.spT (.lf 15769634 15769634) (.lf 16755275 17278387)) (.spT (.lf 15752224 15752224) (.lf 16738888 17262001)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_95_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22092209 22092209) (.lf 27129244 27129244)) (.spT (.lf 22054321 22054321) (.lf 27089043 27089043))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_95 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10970153 10970153) (.lf 13496509 13496509)) (.spT (.lf 10952793 10952793) (.lf 13478482 13478482))) (.spC (.spT (.lf 16022865 16022865) (.lf 17018612 17538849)) (.spT (.lf 16004171 16004171) (.lf 17002000 17522237)))) (.spT (.spC (.spT (.lf 10935515 10935515) (.lf 13460544 13460544)) (.spT (.lf 10918318 10918318) (.lf 13442694 13442694))) (.spC (.spT (.lf 15985573 15985573) (.lf 16985340 17513716)) (.spT (.lf 15967070 15967070) (.lf 16960471 17480558))))) (.spC (.spT (.lf 22328561 22328561) (.lf 27380604 27380604)) (.spT (.lf 22288064 22288064) (.lf 27337468 27337468)))) (.spT (.spC (.spT (.spC (.spT (.lf 10901201 10901201) (.lf 13424931 13424931)) (.spT (.lf 10884164 10884164) (.lf 13407256 13407256))) (.spC (.spT (.lf 15948662 15948662) (.lf 16943957 17466429)) (.spT (.lf 15930347 15930347) (.lf 16919161 17441633)))) (.spT (.spC (.spT (.lf 10867207 10867207) (.lf 13389666 13389666)) (.spT (.lf 10850328 10850328) (.lf 13372162 13372162))) (.spC (.spT (.lf 15912126 15912126) (.lf 16902509 17424794)) (.spT (.lf 15893997 15893997) (.lf 16886019 17408304))))) (.spC (.spT (.lf 22248018 22248018) (.lf 27294838 27294838)) (.spT (.lf 22208415 22208415) (.lf 27252707 27252707))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10833528 10833528) (.lf 13354744 13354744)) (.spT (.lf 10816805 10816805) (.lf 13337410 13337410))) (.spC (.spT (.lf 15875960 15875960) (.lf 16866658 17381467)) (.spT (.lf 15858014 15858014) (.lf 16850203 17373240)))) (.spT (.spC (.spT (.lf 10800159 10800159) (.lf 13320159 13320159)) (.spT (.lf 10783590 10783590) (.lf 13302992 13302992))) (.spC (.spT (.lf 15840159 15840159) (.lf 16841895 17356527)) (.spT (.lf 15822394 15822394) (.lf 16809064 17331904))))) (.spC (.spT (.lf 22169250 22169250) (.lf 27211069 27211069)) (.spT (.lf 22130516 22130516) (.lf 27169917 27169917)))) (.spT (.spC (.spT (.spC (.spT (.lf 10767098 10767098) (.lf 13285908 13285908)) (.spT (.lf 10750680 10750680) (.lf 13268906 13268906))) (.spC (.spT (.lf 15804719 15804719) (.lf 16796193 17320783)) (.spT (.lf 15787133 15787133) (.lf 16779759 17304349)))) (.spT (.spC (.spT (.lf 10734339 10734339) (.lf 13251986 13251986)) (.spT (.lf 10718071 10718071) (.lf 13235147 13235147))) (.spC (.spT (.lf 15769634 15769634) (.lf 16755275 17278387)) (.spT (.lf 15752224 15752224) (.lf 16738888 17262001))))) (.spC (.spT (.lf 22092209 22092209) (.lf 27129244 27129244)) (.spT (.lf 22054321 22054321) (.lf 27089043 27089043)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩) (by decide +kernel) c4_B0c_sub_95_p0 c4_B0c_sub_95_p1) c4_B0c_sub_95_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩) (by decide +kernel) c4_B0c_sub_95_p3 c4_B0c_sub_95_p4) c4_B0c_sub_95_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩) (by decide +kernel) c4_B0c_sub_95_p6 c4_B0c_sub_95_p7) c4_B0c_sub_95_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩) (by decide +kernel) c4_B0c_sub_95_p9 c4_B0c_sub_95_p10) c4_B0c_sub_95_p11)))

private theorem c4_B0c_sub_96_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10701878 10701878) (.lf 13218389 13218389)) (.spT (.lf 10685759 10685759) (.lf 13201711 13201711))) (.spC (.spT (.lf 15734900 15734900) (.lf 16722669 17243843)) (.spT (.lf 15717663 15717663) (.lf 16706315 17227489)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_96_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10669712 10669712) (.lf 13185112 13185112)) (.spT (.lf 10653738 10653738) (.lf 13168592 13168592))) (.spC (.spT (.lf 15700512 15700512) (.lf 16690040 17211018)) (.spT (.lf 15683446 15683446) (.lf 16673725 17194704)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_96_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22016848 22016848) (.lf 27049310 27049310)) (.spT (.lf 21979784 21979784) (.lf 27010036 27010036))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_96_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10637837 10637837) (.lf 13152151 13152151)) (.spT (.lf 10622007 10622007) (.lf 13135788 13135788))) (.spC (.spT (.lf 15666465 15666465) (.lf 16657506 17174645)) (.spT (.lf 15649569 15649569) (.lf 16641223 17158362)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_96_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10606249 10606249) (.lf 13119502 13119502)) (.spT (.lf 10590561 10590561) (.lf 13103293 13103293))) (.spC (.spT (.lf 15632756 15632756) (.lf 16624940 17141845)) (.spT (.lf 15616026 15616026) (.lf 16608704 17125610)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_96_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21943123 21943123) (.lf 26971217 26971217)) (.spT (.lf 21906861 21906861) (.lf 26932846 26932846))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_96_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10574943 10574943) (.lf 13087161 13087161)) (.spT (.lf 10559396 10559396) (.lf 13071105 13071105))) (.spC (.spT (.lf 15599379 15599379) (.lf 16592564 17104545)) (.spT (.lf 15582814 15582814) (.lf 16576360 17088342)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_96_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10543918 10543918) (.lf 13055124 13055124)) (.spT (.lf 10528508 10528508) (.lf 13039218 13039218))) (.spC (.spT (.lf 15566330 15566330) (.lf 16560125 17073140)) (.spT (.lf 15549927 15549927) (.lf 16543953 17056968)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_96_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21870992 21870992) (.lf 26894917 26894917)) (.spT (.lf 21835511 21835511) (.lf 26857425 26857425))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_96_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10513167 10513167) (.lf 13023386 13023386)) (.spT (.lf 10497895 10497895) (.lf 13007629 13007629))) (.spC (.spT (.lf 15533605 15533605) (.lf 16527836 17037636)) (.spT (.lf 15517363 15517363) (.lf 16503637 17021504)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_96_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10482690 10482690) (.lf 12991945 12991945)) (.spT (.lf 10467552 10467552) (.lf 12976334 12976334))) (.spC (.spT (.lf 15501200 15501200) (.lf 16495452 17005059)) (.spT (.lf 15485116 15485116) (.lf 16479359 16988966)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_96_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21800413 21800413) (.lf 26820364 26820364)) (.spT (.lf 21765693 21765693) (.lf 26783729 26783729))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_96 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10701878 10701878) (.lf 13218389 13218389)) (.spT (.lf 10685759 10685759) (.lf 13201711 13201711))) (.spC (.spT (.lf 15734900 15734900) (.lf 16722669 17243843)) (.spT (.lf 15717663 15717663) (.lf 16706315 17227489)))) (.spT (.spC (.spT (.lf 10669712 10669712) (.lf 13185112 13185112)) (.spT (.lf 10653738 10653738) (.lf 13168592 13168592))) (.spC (.spT (.lf 15700512 15700512) (.lf 16690040 17211018)) (.spT (.lf 15683446 15683446) (.lf 16673725 17194704))))) (.spC (.spT (.lf 22016848 22016848) (.lf 27049310 27049310)) (.spT (.lf 21979784 21979784) (.lf 27010036 27010036)))) (.spT (.spC (.spT (.spC (.spT (.lf 10637837 10637837) (.lf 13152151 13152151)) (.spT (.lf 10622007 10622007) (.lf 13135788 13135788))) (.spC (.spT (.lf 15666465 15666465) (.lf 16657506 17174645)) (.spT (.lf 15649569 15649569) (.lf 16641223 17158362)))) (.spT (.spC (.spT (.lf 10606249 10606249) (.lf 13119502 13119502)) (.spT (.lf 10590561 10590561) (.lf 13103293 13103293))) (.spC (.spT (.lf 15632756 15632756) (.lf 16624940 17141845)) (.spT (.lf 15616026 15616026) (.lf 16608704 17125610))))) (.spC (.spT (.lf 21943123 21943123) (.lf 26971217 26971217)) (.spT (.lf 21906861 21906861) (.lf 26932846 26932846))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10574943 10574943) (.lf 13087161 13087161)) (.spT (.lf 10559396 10559396) (.lf 13071105 13071105))) (.spC (.spT (.lf 15599379 15599379) (.lf 16592564 17104545)) (.spT (.lf 15582814 15582814) (.lf 16576360 17088342)))) (.spT (.spC (.spT (.lf 10543918 10543918) (.lf 13055124 13055124)) (.spT (.lf 10528508 10528508) (.lf 13039218 13039218))) (.spC (.spT (.lf 15566330 15566330) (.lf 16560125 17073140)) (.spT (.lf 15549927 15549927) (.lf 16543953 17056968))))) (.spC (.spT (.lf 21870992 21870992) (.lf 26894917 26894917)) (.spT (.lf 21835511 21835511) (.lf 26857425 26857425)))) (.spT (.spC (.spT (.spC (.spT (.lf 10513167 10513167) (.lf 13023386 13023386)) (.spT (.lf 10497895 10497895) (.lf 13007629 13007629))) (.spC (.spT (.lf 15533605 15533605) (.lf 16527836 17037636)) (.spT (.lf 15517363 15517363) (.lf 16503637 17021504)))) (.spT (.spC (.spT (.lf 10482690 10482690) (.lf 12991945 12991945)) (.spT (.lf 10467552 10467552) (.lf 12976334 12976334))) (.spC (.spT (.lf 15501200 15501200) (.lf 16495452 17005059)) (.spT (.lf 15485116 15485116) (.lf 16479359 16988966))))) (.spC (.spT (.lf 21800413 21800413) (.lf 26820364 26820364)) (.spT (.lf 21765693 21765693) (.lf 26783729 26783729)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩) (by decide +kernel) c4_B0c_sub_96_p0 c4_B0c_sub_96_p1) c4_B0c_sub_96_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩) (by decide +kernel) c4_B0c_sub_96_p3 c4_B0c_sub_96_p4) c4_B0c_sub_96_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩) (by decide +kernel) c4_B0c_sub_96_p6 c4_B0c_sub_96_p7) c4_B0c_sub_96_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩) (by decide +kernel) c4_B0c_sub_96_p9 c4_B0c_sub_96_p10) c4_B0c_sub_96_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10970153 10970153) (.lf 13496509 13496509)) (.spT (.lf 10952793 10952793) (.lf 13478482 13478482))) (.spC (.spT (.lf 16022865 16022865) (.lf 17018612 17538849)) (.spT (.lf 16004171 16004171) (.lf 17002000 17522237)))) (.spT (.spC (.spT (.lf 10935515 10935515) (.lf 13460544 13460544)) (.spT (.lf 10918318 10918318) (.lf 13442694 13442694))) (.spC (.spT (.lf 15985573 15985573) (.lf 16985340 17513716)) (.spT (.lf 15967070 15967070) (.lf 16960471 17480558))))) (.spC (.spT (.lf 22328561 22328561) (.lf 27380604 27380604)) (.spT (.lf 22288064 22288064) (.lf 27337468 27337468)))) (.spT (.spC (.spT (.spC (.spT (.lf 10901201 10901201) (.lf 13424931 13424931)) (.spT (.lf 10884164 10884164) (.lf 13407256 13407256))) (.spC (.spT (.lf 15948662 15948662) (.lf 16943957 17466429)) (.spT (.lf 15930347 15930347) (.lf 16919161 17441633)))) (.spT (.spC (.spT (.lf 10867207 10867207) (.lf 13389666 13389666)) (.spT (.lf 10850328 10850328) (.lf 13372162 13372162))) (.spC (.spT (.lf 15912126 15912126) (.lf 16902509 17424794)) (.spT (.lf 15893997 15893997) (.lf 16886019 17408304))))) (.spC (.spT (.lf 22248018 22248018) (.lf 27294838 27294838)) (.spT (.lf 22208415 22208415) (.lf 27252707 27252707))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10833528 10833528) (.lf 13354744 13354744)) (.spT (.lf 10816805 10816805) (.lf 13337410 13337410))) (.spC (.spT (.lf 15875960 15875960) (.lf 16866658 17381467)) (.spT (.lf 15858014 15858014) (.lf 16850203 17373240)))) (.spT (.spC (.spT (.lf 10800159 10800159) (.lf 13320159 13320159)) (.spT (.lf 10783590 10783590) (.lf 13302992 13302992))) (.spC (.spT (.lf 15840159 15840159) (.lf 16841895 17356527)) (.spT (.lf 15822394 15822394) (.lf 16809064 17331904))))) (.spC (.spT (.lf 22169250 22169250) (.lf 27211069 27211069)) (.spT (.lf 22130516 22130516) (.lf 27169917 27169917)))) (.spT (.spC (.spT (.spC (.spT (.lf 10767098 10767098) (.lf 13285908 13285908)) (.spT (.lf 10750680 10750680) (.lf 13268906 13268906))) (.spC (.spT (.lf 15804719 15804719) (.lf 16796193 17320783)) (.spT (.lf 15787133 15787133) (.lf 16779759 17304349)))) (.spT (.spC (.spT (.lf 10734339 10734339) (.lf 13251986 13251986)) (.spT (.lf 10718071 10718071) (.lf 13235147 13235147))) (.spC (.spT (.lf 15769634 15769634) (.lf 16755275 17278387)) (.spT (.lf 15752224 15752224) (.lf 16738888 17262001))))) (.spC (.spT (.lf 22092209 22092209) (.lf 27129244 27129244)) (.spT (.lf 22054321 22054321) (.lf 27089043 27089043)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10701878 10701878) (.lf 13218389 13218389)) (.spT (.lf 10685759 10685759) (.lf 13201711 13201711))) (.spC (.spT (.lf 15734900 15734900) (.lf 16722669 17243843)) (.spT (.lf 15717663 15717663) (.lf 16706315 17227489)))) (.spT (.spC (.spT (.lf 10669712 10669712) (.lf 13185112 13185112)) (.spT (.lf 10653738 10653738) (.lf 13168592 13168592))) (.spC (.spT (.lf 15700512 15700512) (.lf 16690040 17211018)) (.spT (.lf 15683446 15683446) (.lf 16673725 17194704))))) (.spC (.spT (.lf 22016848 22016848) (.lf 27049310 27049310)) (.spT (.lf 21979784 21979784) (.lf 27010036 27010036)))) (.spT (.spC (.spT (.spC (.spT (.lf 10637837 10637837) (.lf 13152151 13152151)) (.spT (.lf 10622007 10622007) (.lf 13135788 13135788))) (.spC (.spT (.lf 15666465 15666465) (.lf 16657506 17174645)) (.spT (.lf 15649569 15649569) (.lf 16641223 17158362)))) (.spT (.spC (.spT (.lf 10606249 10606249) (.lf 13119502 13119502)) (.spT (.lf 10590561 10590561) (.lf 13103293 13103293))) (.spC (.spT (.lf 15632756 15632756) (.lf 16624940 17141845)) (.spT (.lf 15616026 15616026) (.lf 16608704 17125610))))) (.spC (.spT (.lf 21943123 21943123) (.lf 26971217 26971217)) (.spT (.lf 21906861 21906861) (.lf 26932846 26932846))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10574943 10574943) (.lf 13087161 13087161)) (.spT (.lf 10559396 10559396) (.lf 13071105 13071105))) (.spC (.spT (.lf 15599379 15599379) (.lf 16592564 17104545)) (.spT (.lf 15582814 15582814) (.lf 16576360 17088342)))) (.spT (.spC (.spT (.lf 10543918 10543918) (.lf 13055124 13055124)) (.spT (.lf 10528508 10528508) (.lf 13039218 13039218))) (.spC (.spT (.lf 15566330 15566330) (.lf 16560125 17073140)) (.spT (.lf 15549927 15549927) (.lf 16543953 17056968))))) (.spC (.spT (.lf 21870992 21870992) (.lf 26894917 26894917)) (.spT (.lf 21835511 21835511) (.lf 26857425 26857425)))) (.spT (.spC (.spT (.spC (.spT (.lf 10513167 10513167) (.lf 13023386 13023386)) (.spT (.lf 10497895 10497895) (.lf 13007629 13007629))) (.spC (.spT (.lf 15533605 15533605) (.lf 16527836 17037636)) (.spT (.lf 15517363 15517363) (.lf 16503637 17021504)))) (.spT (.spC (.spT (.lf 10482690 10482690) (.lf 12991945 12991945)) (.spT (.lf 10467552 10467552) (.lf 12976334 12976334))) (.spC (.spT (.lf 15501200 15501200) (.lf 16495452 17005059)) (.spT (.lf 15485116 15485116) (.lf 16479359 16988966))))) (.spC (.spT (.lf 21800413 21800413) (.lf 26820364 26820364)) (.spT (.lf 21765693 21765693) (.lf 26783729 26783729)))))) = true) :=
  ⟨c4_B0c_sub_95, c4_B0c_sub_96⟩
