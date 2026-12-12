-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P06_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:32:56.833379+00:00
-- url     : https://prove2.me/submissions/8aa18056-cb5f-40ed-bb17-96b2c6f02aed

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

private theorem c4_B0c_sub_97_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10452481 10452481) (.lf 12960796 12960796)) (.spT (.lf 10437476 10437476) (.lf 12945329 12945329))) (.spC (.spT (.lf 15469111 15469111) (.lf 16458198 16965305)) (.spT (.lf 15453183 15453183) (.lf 16442133 16949241)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_97_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10422537 10422537) (.lf 12929935 12929935)) (.spT (.lf 10407663 10407663) (.lf 12914611 12914611))) (.spC (.spT (.lf 15437333 15437333) (.lf 16433975 16933670)) (.spT (.lf 15421559 15421559) (.lf 16417942 16917637)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_97_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21731346 21731346) (.lf 26747513 26747513)) (.spT (.lf 21697367 21697367) (.lf 26711712 26711712))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_97_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10392855 10392855) (.lf 12899359 12899359)) (.spT (.lf 10378111 10378111) (.lf 12884176 12884176))) (.spC (.spT (.lf 15405863 15405863) (.lf 16395636 16901092)) (.spT (.lf 15390242 15390242) (.lf 16387638 16885096)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_97_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10363432 10363432) (.lf 12869064 12869064)) (.spT (.lf 10348816 10348816) (.lf 12854021 12854021))) (.spC (.spT (.lf 15374696 15374696) (.lf 16366851 16868894)) (.spT (.lf 15359226 15359226) (.lf 16350868 16852911)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_97_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21663752 21663752) (.lf 26676320 26676320)) (.spT (.lf 21630496 21630496) (.lf 26641332 26641332))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_97_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10334264 10334264) (.lf 12839047 12839047)) (.spT (.lf 10319774 10319774) (.lf 12824141 12824141))) (.spC (.spT (.lf 15343830 15343830) (.lf 16339709 16838577)) (.spT (.lf 15328508 15328508) (.lf 16323783 16822652)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_97_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10305348 10305348) (.lf 12809304 12809304)) (.spT (.lf 10290983 10290983) (.lf 12794534 12794534))) (.spC (.spT (.lf 15313259 15313259) (.lf 16310999 16805281)) (.spT (.lf 15298084 15298084) (.lf 16295086 16789368)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_97_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21597595 21597595) (.lf 26606744 26606744)) (.spT (.lf 21565044 21565044) (.lf 26572549 26572549))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_97_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10276681 10276681) (.lf 12779831 12779831)) (.spT (.lf 10262440 10262440) (.lf 12765195 12765195))) (.spC (.spT (.lf 15282982 15282982) (.lf 16279196 16772590)) (.spT (.lf 15267951 15267951) (.lf 16263314 16756708)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_97_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10248260 10248260) (.lf 12750626 12750626)) (.spT (.lf 10234140 10234140) (.lf 12736123 12736123))) (.spC (.spT (.lf 15252992 15252992) (.lf 16247370 16740605)) (.spT (.lf 15238105 15238105) (.lf 16239444 16724754)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_97_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21532838 21532838) (.lf 26538743 26538743)) (.spT (.lf 21500974 21500974) (.lf 26505322 26505322))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_97 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10452481 10452481) (.lf 12960796 12960796)) (.spT (.lf 10437476 10437476) (.lf 12945329 12945329))) (.spC (.spT (.lf 15469111 15469111) (.lf 16458198 16965305)) (.spT (.lf 15453183 15453183) (.lf 16442133 16949241)))) (.spT (.spC (.spT (.lf 10422537 10422537) (.lf 12929935 12929935)) (.spT (.lf 10407663 10407663) (.lf 12914611 12914611))) (.spC (.spT (.lf 15437333 15437333) (.lf 16433975 16933670)) (.spT (.lf 15421559 15421559) (.lf 16417942 16917637))))) (.spC (.spT (.lf 21731346 21731346) (.lf 26747513 26747513)) (.spT (.lf 21697367 21697367) (.lf 26711712 26711712)))) (.spT (.spC (.spT (.spC (.spT (.lf 10392855 10392855) (.lf 12899359 12899359)) (.spT (.lf 10378111 10378111) (.lf 12884176 12884176))) (.spC (.spT (.lf 15405863 15405863) (.lf 16395636 16901092)) (.spT (.lf 15390242 15390242) (.lf 16387638 16885096)))) (.spT (.spC (.spT (.lf 10363432 10363432) (.lf 12869064 12869064)) (.spT (.lf 10348816 10348816) (.lf 12854021 12854021))) (.spC (.spT (.lf 15374696 15374696) (.lf 16366851 16868894)) (.spT (.lf 15359226 15359226) (.lf 16350868 16852911))))) (.spC (.spT (.lf 21663752 21663752) (.lf 26676320 26676320)) (.spT (.lf 21630496 21630496) (.lf 26641332 26641332))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10334264 10334264) (.lf 12839047 12839047)) (.spT (.lf 10319774 10319774) (.lf 12824141 12824141))) (.spC (.spT (.lf 15343830 15343830) (.lf 16339709 16838577)) (.spT (.lf 15328508 15328508) (.lf 16323783 16822652)))) (.spT (.spC (.spT (.lf 10305348 10305348) (.lf 12809304 12809304)) (.spT (.lf 10290983 10290983) (.lf 12794534 12794534))) (.spC (.spT (.lf 15313259 15313259) (.lf 16310999 16805281)) (.spT (.lf 15298084 15298084) (.lf 16295086 16789368))))) (.spC (.spT (.lf 21597595 21597595) (.lf 26606744 26606744)) (.spT (.lf 21565044 21565044) (.lf 26572549 26572549)))) (.spT (.spC (.spT (.spC (.spT (.lf 10276681 10276681) (.lf 12779831 12779831)) (.spT (.lf 10262440 10262440) (.lf 12765195 12765195))) (.spC (.spT (.lf 15282982 15282982) (.lf 16279196 16772590)) (.spT (.lf 15267951 15267951) (.lf 16263314 16756708)))) (.spT (.spC (.spT (.lf 10248260 10248260) (.lf 12750626 12750626)) (.spT (.lf 10234140 10234140) (.lf 12736123 12736123))) (.spC (.spT (.lf 15252992 15252992) (.lf 16247370 16740605)) (.spT (.lf 15238105 15238105) (.lf 16239444 16724754))))) (.spC (.spT (.lf 21532838 21532838) (.lf 26538743 26538743)) (.spT (.lf 21500974 21500974) (.lf 26505322 26505322)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩) (by decide +kernel) c4_B0c_sub_97_p0 c4_B0c_sub_97_p1) c4_B0c_sub_97_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩) (by decide +kernel) c4_B0c_sub_97_p3 c4_B0c_sub_97_p4) c4_B0c_sub_97_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩) (by decide +kernel) c4_B0c_sub_97_p6 c4_B0c_sub_97_p7) c4_B0c_sub_97_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩) (by decide +kernel) c4_B0c_sub_97_p9 c4_B0c_sub_97_p10) c4_B0c_sub_97_p11)))

private theorem c4_B0c_sub_98_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10220081 10220081) (.lf 12721685 12721685)) (.spT (.lf 10206082 10206082) (.lf 12707312 12707312))) (.spC (.spT (.lf 15223289 15223289) (.lf 16216568 16710375)) (.spT (.lf 15208542 15208542) (.lf 16208658 16694554)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_98_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10192143 10192143) (.lf 12693005 12693005)) (.spT (.lf 10178263 10178263) (.lf 12678761 12678761))) (.spC (.spT (.lf 15193866 15193866) (.lf 16196043 16683002)) (.spT (.lf 15179260 15179260) (.lf 16180227 16667186)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_98_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21469447 21469447) (.lf 26472280 26472280)) (.spT (.lf 21438253 21438253) (.lf 26439612 26439612))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_98_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10164441 10164441) (.lf 12664582 12664582)) (.spT (.lf 10150678 10150678) (.lf 12650466 12650466))) (.spC (.spT (.lf 15164722 15164722) (.lf 16164426 16653540)) (.spT (.lf 15150254 15150254) (.lf 16148640 16637755)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_98_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10136974 10136974) (.lf 12636413 12636413)) (.spT (.lf 10123327 10123327) (.lf 12622424 12622424))) (.spC (.spT (.lf 15135853 15135853) (.lf 16132951 16621870)) (.spT (.lf 15121521 15121521) (.lf 16125077 16606123)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_98_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21407388 21407388) (.lf 26407315 26407315)) (.spT (.lf 21376848 21376848) (.lf 26375384 26375384))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_98_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10109737 10109737) (.lf 12608496 12608496)) (.spT (.lf 10096204 10096204) (.lf 12594631 12594631))) (.spC (.spT (.lf 15107256 15107256) (.lf 16109291 16586488)) (.spT (.lf 15093058 15093058) (.lf 16093575 16578630)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_98_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10082729 10082729) (.lf 12580827 12580827)) (.spT (.lf 10069309 10069309) (.lf 12567085 12567085))) (.spC (.spT (.lf 15078926 15078926) (.lf 16077889 16556140)) (.spT (.lf 15064861 15064861) (.lf 16070046 16548297)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_98_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21346629 21346629) (.lf 26343814 26343814)) (.spT (.lf 21316727 21316727) (.lf 26312601 26312601))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_98_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10055946 10055946) (.lf 12553404 12553404)) (.spT (.lf 10042638 10042638) (.lf 12539783 12539783))) (.spC (.spT (.lf 15050862 15050862) (.lf 16057411 16533501)) (.spT (.lf 15036928 15036928) (.lf 16041730 16517820)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_98_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10029386 10029386) (.lf 12526223 12526223)) (.spT (.lf 10016189 10016189) (.lf 12512722 12512722))) (.spC (.spT (.lf 15023059 15023059) (.lf 16023031 16499004)) (.spT (.lf 15009255 15009255) (.lf 16015215 16491188)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_98_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21287139 21287139) (.lf 26281740 26281740)) (.spT (.lf 21257860 21257860) (.lf 26251228 26251228))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_98 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10220081 10220081) (.lf 12721685 12721685)) (.spT (.lf 10206082 10206082) (.lf 12707312 12707312))) (.spC (.spT (.lf 15223289 15223289) (.lf 16216568 16710375)) (.spT (.lf 15208542 15208542) (.lf 16208658 16694554)))) (.spT (.spC (.spT (.lf 10192143 10192143) (.lf 12693005 12693005)) (.spT (.lf 10178263 10178263) (.lf 12678761 12678761))) (.spC (.spT (.lf 15193866 15193866) (.lf 16196043 16683002)) (.spT (.lf 15179260 15179260) (.lf 16180227 16667186))))) (.spC (.spT (.lf 21469447 21469447) (.lf 26472280 26472280)) (.spT (.lf 21438253 21438253) (.lf 26439612 26439612)))) (.spT (.spC (.spT (.spC (.spT (.lf 10164441 10164441) (.lf 12664582 12664582)) (.spT (.lf 10150678 10150678) (.lf 12650466 12650466))) (.spC (.spT (.lf 15164722 15164722) (.lf 16164426 16653540)) (.spT (.lf 15150254 15150254) (.lf 16148640 16637755)))) (.spT (.spC (.spT (.lf 10136974 10136974) (.lf 12636413 12636413)) (.spT (.lf 10123327 10123327) (.lf 12622424 12622424))) (.spC (.spT (.lf 15135853 15135853) (.lf 16132951 16621870)) (.spT (.lf 15121521 15121521) (.lf 16125077 16606123))))) (.spC (.spT (.lf 21407388 21407388) (.lf 26407315 26407315)) (.spT (.lf 21376848 21376848) (.lf 26375384 26375384))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10109737 10109737) (.lf 12608496 12608496)) (.spT (.lf 10096204 10096204) (.lf 12594631 12594631))) (.spC (.spT (.lf 15107256 15107256) (.lf 16109291 16586488)) (.spT (.lf 15093058 15093058) (.lf 16093575 16578630)))) (.spT (.spC (.spT (.lf 10082729 10082729) (.lf 12580827 12580827)) (.spT (.lf 10069309 10069309) (.lf 12567085 12567085))) (.spC (.spT (.lf 15078926 15078926) (.lf 16077889 16556140)) (.spT (.lf 15064861 15064861) (.lf 16070046 16548297))))) (.spC (.spT (.lf 21346629 21346629) (.lf 26343814 26343814)) (.spT (.lf 21316727 21316727) (.lf 26312601 26312601)))) (.spT (.spC (.spT (.spC (.spT (.lf 10055946 10055946) (.lf 12553404 12553404)) (.spT (.lf 10042638 10042638) (.lf 12539783 12539783))) (.spC (.spT (.lf 15050862 15050862) (.lf 16057411 16533501)) (.spT (.lf 15036928 15036928) (.lf 16041730 16517820)))) (.spT (.spC (.spT (.lf 10029386 10029386) (.lf 12526223 12526223)) (.spT (.lf 10016189 10016189) (.lf 12512722 12512722))) (.spC (.spT (.lf 15023059 15023059) (.lf 16023031 16499004)) (.spT (.lf 15009255 15009255) (.lf 16015215 16491188))))) (.spC (.spT (.lf 21287139 21287139) (.lf 26281740 26281740)) (.spT (.lf 21257860 21257860) (.lf 26251228 26251228)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩) (by decide +kernel) c4_B0c_sub_98_p0 c4_B0c_sub_98_p1) c4_B0c_sub_98_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩) (by decide +kernel) c4_B0c_sub_98_p3 c4_B0c_sub_98_p4) c4_B0c_sub_98_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩) (by decide +kernel) c4_B0c_sub_98_p6 c4_B0c_sub_98_p7) c4_B0c_sub_98_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩) (by decide +kernel) c4_B0c_sub_98_p9 c4_B0c_sub_98_p10) c4_B0c_sub_98_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10452481 10452481) (.lf 12960796 12960796)) (.spT (.lf 10437476 10437476) (.lf 12945329 12945329))) (.spC (.spT (.lf 15469111 15469111) (.lf 16458198 16965305)) (.spT (.lf 15453183 15453183) (.lf 16442133 16949241)))) (.spT (.spC (.spT (.lf 10422537 10422537) (.lf 12929935 12929935)) (.spT (.lf 10407663 10407663) (.lf 12914611 12914611))) (.spC (.spT (.lf 15437333 15437333) (.lf 16433975 16933670)) (.spT (.lf 15421559 15421559) (.lf 16417942 16917637))))) (.spC (.spT (.lf 21731346 21731346) (.lf 26747513 26747513)) (.spT (.lf 21697367 21697367) (.lf 26711712 26711712)))) (.spT (.spC (.spT (.spC (.spT (.lf 10392855 10392855) (.lf 12899359 12899359)) (.spT (.lf 10378111 10378111) (.lf 12884176 12884176))) (.spC (.spT (.lf 15405863 15405863) (.lf 16395636 16901092)) (.spT (.lf 15390242 15390242) (.lf 16387638 16885096)))) (.spT (.spC (.spT (.lf 10363432 10363432) (.lf 12869064 12869064)) (.spT (.lf 10348816 10348816) (.lf 12854021 12854021))) (.spC (.spT (.lf 15374696 15374696) (.lf 16366851 16868894)) (.spT (.lf 15359226 15359226) (.lf 16350868 16852911))))) (.spC (.spT (.lf 21663752 21663752) (.lf 26676320 26676320)) (.spT (.lf 21630496 21630496) (.lf 26641332 26641332))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10334264 10334264) (.lf 12839047 12839047)) (.spT (.lf 10319774 10319774) (.lf 12824141 12824141))) (.spC (.spT (.lf 15343830 15343830) (.lf 16339709 16838577)) (.spT (.lf 15328508 15328508) (.lf 16323783 16822652)))) (.spT (.spC (.spT (.lf 10305348 10305348) (.lf 12809304 12809304)) (.spT (.lf 10290983 10290983) (.lf 12794534 12794534))) (.spC (.spT (.lf 15313259 15313259) (.lf 16310999 16805281)) (.spT (.lf 15298084 15298084) (.lf 16295086 16789368))))) (.spC (.spT (.lf 21597595 21597595) (.lf 26606744 26606744)) (.spT (.lf 21565044 21565044) (.lf 26572549 26572549)))) (.spT (.spC (.spT (.spC (.spT (.lf 10276681 10276681) (.lf 12779831 12779831)) (.spT (.lf 10262440 10262440) (.lf 12765195 12765195))) (.spC (.spT (.lf 15282982 15282982) (.lf 16279196 16772590)) (.spT (.lf 15267951 15267951) (.lf 16263314 16756708)))) (.spT (.spC (.spT (.lf 10248260 10248260) (.lf 12750626 12750626)) (.spT (.lf 10234140 10234140) (.lf 12736123 12736123))) (.spC (.spT (.lf 15252992 15252992) (.lf 16247370 16740605)) (.spT (.lf 15238105 15238105) (.lf 16239444 16724754))))) (.spC (.spT (.lf 21532838 21532838) (.lf 26538743 26538743)) (.spT (.lf 21500974 21500974) (.lf 26505322 26505322)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10220081 10220081) (.lf 12721685 12721685)) (.spT (.lf 10206082 10206082) (.lf 12707312 12707312))) (.spC (.spT (.lf 15223289 15223289) (.lf 16216568 16710375)) (.spT (.lf 15208542 15208542) (.lf 16208658 16694554)))) (.spT (.spC (.spT (.lf 10192143 10192143) (.lf 12693005 12693005)) (.spT (.lf 10178263 10178263) (.lf 12678761 12678761))) (.spC (.spT (.lf 15193866 15193866) (.lf 16196043 16683002)) (.spT (.lf 15179260 15179260) (.lf 16180227 16667186))))) (.spC (.spT (.lf 21469447 21469447) (.lf 26472280 26472280)) (.spT (.lf 21438253 21438253) (.lf 26439612 26439612)))) (.spT (.spC (.spT (.spC (.spT (.lf 10164441 10164441) (.lf 12664582 12664582)) (.spT (.lf 10150678 10150678) (.lf 12650466 12650466))) (.spC (.spT (.lf 15164722 15164722) (.lf 16164426 16653540)) (.spT (.lf 15150254 15150254) (.lf 16148640 16637755)))) (.spT (.spC (.spT (.lf 10136974 10136974) (.lf 12636413 12636413)) (.spT (.lf 10123327 10123327) (.lf 12622424 12622424))) (.spC (.spT (.lf 15135853 15135853) (.lf 16132951 16621870)) (.spT (.lf 15121521 15121521) (.lf 16125077 16606123))))) (.spC (.spT (.lf 21407388 21407388) (.lf 26407315 26407315)) (.spT (.lf 21376848 21376848) (.lf 26375384 26375384))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10109737 10109737) (.lf 12608496 12608496)) (.spT (.lf 10096204 10096204) (.lf 12594631 12594631))) (.spC (.spT (.lf 15107256 15107256) (.lf 16109291 16586488)) (.spT (.lf 15093058 15093058) (.lf 16093575 16578630)))) (.spT (.spC (.spT (.lf 10082729 10082729) (.lf 12580827 12580827)) (.spT (.lf 10069309 10069309) (.lf 12567085 12567085))) (.spC (.spT (.lf 15078926 15078926) (.lf 16077889 16556140)) (.spT (.lf 15064861 15064861) (.lf 16070046 16548297))))) (.spC (.spT (.lf 21346629 21346629) (.lf 26343814 26343814)) (.spT (.lf 21316727 21316727) (.lf 26312601 26312601)))) (.spT (.spC (.spT (.spC (.spT (.lf 10055946 10055946) (.lf 12553404 12553404)) (.spT (.lf 10042638 10042638) (.lf 12539783 12539783))) (.spC (.spT (.lf 15050862 15050862) (.lf 16057411 16533501)) (.spT (.lf 15036928 15036928) (.lf 16041730 16517820)))) (.spT (.spC (.spT (.lf 10029386 10029386) (.lf 12526223 12526223)) (.spT (.lf 10016189 10016189) (.lf 12512722 12512722))) (.spC (.spT (.lf 15023059 15023059) (.lf 16023031 16499004)) (.spT (.lf 15009255 15009255) (.lf 16015215 16491188))))) (.spC (.spT (.lf 21287139 21287139) (.lf 26281740 26281740)) (.spT (.lf 21257860 21257860) (.lf 26251228 26251228)))))) = true) :=
  ⟨c4_B0c_sub_97, c4_B0c_sub_98⟩
