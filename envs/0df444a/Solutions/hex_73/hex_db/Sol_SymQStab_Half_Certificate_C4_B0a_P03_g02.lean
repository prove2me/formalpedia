-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P03_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:13:56.999978+00:00
-- url     : https://prove2.me/submissions/8a249496-3153-4d29-abc4-4e50e19d5ca3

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_57_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93199053 93199053) (.lf 100816449 103278062)) (.spT (.lf 93132719 93132719) (.lf 100767150 103228763))) (.lf 137392817 137392817)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_57_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93083220 93083220) (.lf 100748930 103201257)) (.spT (.lf 93048950 93048950) (.lf 100748930 103201257))) (.lf 137618643 137618643)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_57_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93028488 93028488) (.lf 100798220 103249194)) (.spT (.lf 93020573 93020573) (.lf 100798220 103249194))) (.lf 137894782 137894782)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_57_p3 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93024085 93024085) (.lf 100847414 103247768)) (.spT (.lf 93038021 93038021) (.lf 100896680 103297033))) (.lf 138211585 138211585)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_57_p4 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93061486 93061486) (.lf 100994060 103358667)) (.spT (.lf 93093676 93093676) (.lf 100994060 103408028))) (.lf 138561461 138561461)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_57_p5 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93133867 93133867) (.lf 101107306 103486320)) (.spT (.lf 93181407 93181407) (.lf 101156699 103535712))) (.lf 138938372 138938372)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_57_p6 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93235708 93235708) (.lf 101269979 103646699)) (.spT (.lf 93296234 93296234) (.lf 101418107 103745451))) (.lf 139337471 139337471)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_57_p7 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93362503 93362503) (.lf 101467966 103793032)) (.spT (.lf 93434073 93434073) (.lf 101566959 103892025))) (.lf 139754831 139754831)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_57_p8 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93510544 93510544) (.lf 101663552 103985498)) (.spT (.lf 93591550 93591550) (.lf 101762833 104084779))) (.lf 140187251 140187251)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_57_p9 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93676755 93676755) (.lf 101912119 104240660)) (.spT (.lf 93765855 93765855) (.lf 102011642 104340183))) (.lf 140632100 140632100)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_57_p10 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93858569 93858569) (.lf 102111532 104468955)) (.spT (.lf 93954638 93954638) (.lf 102261328 104568819))) (.lf 141087203 141087203)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_57_p11 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94053826 94053826) (.lf 102411003 104684022)) (.spT (.lf 94155915 94155915) (.lf 102511112 104834184))) (.lf 141550753 141550753)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_57_p12 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94260704 94260704) (.lf 102660652 104963134)) (.spT (.lf 94368007 94368007) (.lf 102761103 105063584))) (.lf 142021240 142021240)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_57_p13 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94477652 94477652) (.lf 102962004 105220473)) (.spT (.lf 94589481 94589481) (.lf 103062750 105371591))) (.lf 142497400 142497400)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_57_p14 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94703348 94703348) (.lf 103213377 105459595)) (.spT (.lf 94819115 94819115) (.lf 103314467 105611231))) (.lf 142978165 142978165)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_57_p15 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94936656 94936656) (.lf 103479994 105773990)) (.spT (.lf 95055855 95055855) (.lf 103631724 105925720))) (.lf 143462635 143462635)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_57 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 93199053 93199053) (.lf 100816449 103278062)) (.spT (.lf 93132719 93132719) (.lf 100767150 103228763))) (.lf 137392817 137392817)) (.spT (.spC (.spT (.lf 93083220 93083220) (.lf 100748930 103201257)) (.spT (.lf 93048950 93048950) (.lf 100748930 103201257))) (.lf 137618643 137618643))) (.spC (.spT (.spC (.spT (.lf 93028488 93028488) (.lf 100798220 103249194)) (.spT (.lf 93020573 93020573) (.lf 100798220 103249194))) (.lf 137894782 137894782)) (.spT (.spC (.spT (.lf 93024085 93024085) (.lf 100847414 103247768)) (.spT (.lf 93038021 93038021) (.lf 100896680 103297033))) (.lf 138211585 138211585)))) (.spC (.spC (.spT (.spC (.spT (.lf 93061486 93061486) (.lf 100994060 103358667)) (.spT (.lf 93093676 93093676) (.lf 100994060 103408028))) (.lf 138561461 138561461)) (.spT (.spC (.spT (.lf 93133867 93133867) (.lf 101107306 103486320)) (.spT (.lf 93181407 93181407) (.lf 101156699 103535712))) (.lf 138938372 138938372))) (.spC (.spT (.spC (.spT (.lf 93235708 93235708) (.lf 101269979 103646699)) (.spT (.lf 93296234 93296234) (.lf 101418107 103745451))) (.lf 139337471 139337471)) (.spT (.spC (.spT (.lf 93362503 93362503) (.lf 101467966 103793032)) (.spT (.lf 93434073 93434073) (.lf 101566959 103892025))) (.lf 139754831 139754831))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 93510544 93510544) (.lf 101663552 103985498)) (.spT (.lf 93591550 93591550) (.lf 101762833 104084779))) (.lf 140187251 140187251)) (.spT (.spC (.spT (.lf 93676755 93676755) (.lf 101912119 104240660)) (.spT (.lf 93765855 93765855) (.lf 102011642 104340183))) (.lf 140632100 140632100))) (.spC (.spT (.spC (.spT (.lf 93858569 93858569) (.lf 102111532 104468955)) (.spT (.lf 93954638 93954638) (.lf 102261328 104568819))) (.lf 141087203 141087203)) (.spT (.spC (.spT (.lf 94053826 94053826) (.lf 102411003 104684022)) (.spT (.lf 94155915 94155915) (.lf 102511112 104834184))) (.lf 141550753 141550753)))) (.spC (.spC (.spT (.spC (.spT (.lf 94260704 94260704) (.lf 102660652 104963134)) (.spT (.lf 94368007 94368007) (.lf 102761103 105063584))) (.lf 142021240 142021240)) (.spT (.spC (.spT (.lf 94477652 94477652) (.lf 102962004 105220473)) (.spT (.lf 94589481 94589481) (.lf 103062750 105371591))) (.lf 142497400 142497400))) (.spC (.spT (.spC (.spT (.lf 94703348 94703348) (.lf 103213377 105459595)) (.spT (.lf 94819115 94819115) (.lf 103314467 105611231))) (.lf 142978165 142978165)) (.spT (.spC (.spT (.lf 94936656 94936656) (.lf 103479994 105773990)) (.spT (.lf 95055855 95055855) (.lf 103631724 105925720))) (.lf 143462635 143462635)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B0a_sub_57_p0 c4_B0a_sub_57_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B0a_sub_57_p2 c4_B0a_sub_57_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B0a_sub_57_p4 c4_B0a_sub_57_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) c4_B0a_sub_57_p6 c4_B0a_sub_57_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) c4_B0a_sub_57_p8 c4_B0a_sub_57_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) c4_B0a_sub_57_p10 c4_B0a_sub_57_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) c4_B0a_sub_57_p12 c4_B0a_sub_57_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) c4_B0a_sub_57_p14 c4_B0a_sub_57_p15))))

private theorem c4_B0a_sub_58_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 172776132 172776132) (.lf 186228123 194953272)) (.spT (.lf 173262138 173262138) (.lf 186866828 195500733))) (.spC (.lf 254035550 270510935) (.lf 254035550 270510935))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_58_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 173792179 173792179) (.lf 187556094 196162691)) (.spT (.lf 174357007 174357007) (.lf 188288378 196803439))) (.spC (.lf 256027986 272537141) (.lf 256027986 272537141))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_58_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 174949401 174949401) (.lf 188930795 197490290)) (.spT (.lf 175563665 175563665) (.lf 189669527 198229023))) (.spC (.lf 258282713 274722020) (.lf 258282713 274722020))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_58_p3 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 176195268 176195268) (.lf 190506310 199034874)) (.spT (.lf 176840575 176840575) (.lf 191251567 199780131))) (.spC (.lf 261447182 277041886) (.lf 261447182 277041886))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_58_p4 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 177496651 177496651) (.lf 192002427 200495861)) (.spT (.lf 178161111 178161111) (.lf 192754272 201247706))) (.spC (.lf 263758378 279380417) (.lf 263758378 279380417))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_58_p5 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 178832006 178832006) (.lf 193601756 202063740)) (.spT (.lf 179507738 179507738) (.lf 194360235 202822219))) (.spC (.lf 266085658 282638085) (.lf 266085658 282638085))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_58_p6 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 180186991 180186991) (.lf 195216008 203648011)) (.spT (.lf 180868677 180868677) (.lf 195885211 204412814))) (.spC (.lf 268304281 284894184) (.lf 268304281 284894184))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_58_p7 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 181551896 181551896) (.lf 196650811 205148982)) (.spT (.lf 182235899 182235899) (.lf 197421991 205920162))) (.spC (.lf 270541246 287168936) (.lf 270541246 287168936))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_58 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 172776132 172776132) (.lf 186228123 194953272)) (.spT (.lf 173262138 173262138) (.lf 186866828 195500733))) (.spC (.lf 254035550 270510935) (.lf 254035550 270510935))) (.spT (.spC (.spT (.lf 173792179 173792179) (.lf 187556094 196162691)) (.spT (.lf 174357007 174357007) (.lf 188288378 196803439))) (.spC (.lf 256027986 272537141) (.lf 256027986 272537141)))) (.spC (.spT (.spC (.spT (.lf 174949401 174949401) (.lf 188930795 197490290)) (.spT (.lf 175563665 175563665) (.lf 189669527 198229023))) (.spC (.lf 258282713 274722020) (.lf 258282713 274722020))) (.spT (.spC (.spT (.lf 176195268 176195268) (.lf 190506310 199034874)) (.spT (.lf 176840575 176840575) (.lf 191251567 199780131))) (.spC (.lf 261447182 277041886) (.lf 261447182 277041886))))) (.spC (.spC (.spT (.spC (.spT (.lf 177496651 177496651) (.lf 192002427 200495861)) (.spT (.lf 178161111 178161111) (.lf 192754272 201247706))) (.spC (.lf 263758378 279380417) (.lf 263758378 279380417))) (.spT (.spC (.spT (.lf 178832006 178832006) (.lf 193601756 202063740)) (.spT (.lf 179507738 179507738) (.lf 194360235 202822219))) (.spC (.lf 266085658 282638085) (.lf 266085658 282638085)))) (.spC (.spT (.spC (.spT (.lf 180186991 180186991) (.lf 195216008 203648011)) (.spT (.lf 180868677 180868677) (.lf 195885211 204412814))) (.spC (.lf 268304281 284894184) (.lf 268304281 284894184))) (.spT (.spC (.spT (.lf 181551896 181551896) (.lf 196650811 205148982)) (.spT (.lf 182235899 182235899) (.lf 197421991 205920162))) (.spC (.lf 270541246 287168936) (.lf 270541246 287168936)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) c4_B0a_sub_58_p0 c4_B0a_sub_58_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) c4_B0a_sub_58_p2 c4_B0a_sub_58_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) c4_B0a_sub_58_p4 c4_B0a_sub_58_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) c4_B0a_sub_58_p6 c4_B0a_sub_58_p7)))

private theorem c4_B0a_sub_59_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 320656116 346813908) (.lf 353066519 385430559)) (.spT (.lf 323772449 349863180) (.lf 356881580 389245619))) (.spC (.lf 484478618 546814640) (.lf 484478618 546814640))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_59_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 326853019 352989507) (.lf 360665400 393141710)) (.spT (.lf 330384830 356810561) (.lf 364562571 396684592))) (.spC (.lf 495478626 558187530) (.lf 495478626 558187530))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_59_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 333630813 360129635) (.lf 368144345 400395423)) (.spT (.lf 336908129 363168216) (.lf 371760694 404192589))) (.spC (.lf 503777530 566755856) (.lf 505753128 569225353))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_59_p3 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 340092595 366192635) (.lf 410456581 449749868)) (.spT (.lf 342689957 369465412) (.lf 414484614 453842637))) (.spC (.spT (.lf 480073597 535362387) (.lf 514221092 577544586)) (.lf 516237645 580065278))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_59 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 320656116 346813908) (.lf 353066519 385430559)) (.spT (.lf 323772449 349863180) (.lf 356881580 389245619))) (.spC (.lf 484478618 546814640) (.lf 484478618 546814640))) (.spT (.spC (.spT (.lf 326853019 352989507) (.lf 360665400 393141710)) (.spT (.lf 330384830 356810561) (.lf 364562571 396684592))) (.spC (.lf 495478626 558187530) (.lf 495478626 558187530)))) (.spC (.spT (.spC (.spT (.lf 333630813 360129635) (.lf 368144345 400395423)) (.spT (.lf 336908129 363168216) (.lf 371760694 404192589))) (.spC (.lf 503777530 566755856) (.lf 505753128 569225353))) (.spT (.spC (.spT (.lf 340092595 366192635) (.lf 410456581 449749868)) (.spT (.lf 342689957 369465412) (.lf 414484614 453842637))) (.spC (.spT (.lf 480073597 535362387) (.lf 514221092 577544586)) (.lf 516237645 580065278))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B0a_sub_59_p0 c4_B0a_sub_59_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) c4_B0a_sub_59_p2 c4_B0a_sub_59_p3))

private theorem c4_B0a_sub_60_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 610324879 712602279) (.lf 610324879 712602279)) (.lf 732389855 884543266)) (.spT (.spC (.lf 624798987 727180144) (.lf 624798987 727180144)) (.lf 749758784 903198783))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_60_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 850009176 1064113863) (.lf 910470079 1156583480)) (.spT (.lf 871987930 1085762268) (.lf 932062255 1180424841))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_60_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 639772726 742016095) (.lf 768825594 921866367)) (.spT (.lf 652278080 756759877) (.lf 782733696 939117190))) (.spC (.spT (.lf 890866731 1106922948) (.lf 954233821 1203837321)) (.spT (.lf 910195201 1129331915) (.lf 974937119 1224540618)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_60 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 610324879 712602279) (.lf 610324879 712602279)) (.lf 732389855 884543266)) (.spT (.spC (.lf 624798987 727180144) (.lf 624798987 727180144)) (.lf 749758784 903198783))) (.spC (.spT (.lf 850009176 1064113863) (.lf 910470079 1156583480)) (.spT (.lf 871987930 1085762268) (.lf 932062255 1180424841)))) (.spT (.spC (.spT (.lf 639772726 742016095) (.lf 768825594 921866367)) (.spT (.lf 652278080 756759877) (.lf 782733696 939117190))) (.spC (.spT (.lf 890866731 1106922948) (.lf 954233821 1203837321)) (.spT (.lf 910195201 1129331915) (.lf 974937119 1224540618))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0a_sub_60_p0 c4_B0a_sub_60_p1) c4_B0a_sub_60_p2)

private theorem c4_B0a_sub_61_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.spC (.lf 1152026956 1567436474) (.lf 1152026956 1567436474)) (.spC (.lf 1368647409 1990830996) (.lf 1368647409 1990830996))) (.spT (.spC (.lf 1204809067 1619473241) (.lf 1204809067 1619473241)) (.lf 1431354362 2062266317))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_61_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.spC (.lf 1579495496 2476195585) (.lf 1579495496 2476195585)) (.lf 1684795196 2739444834)) (.spT (.lf 1649130440 2549364163) (.lf 1755415354 2816790721))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_61 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1152026956 1567436474) (.lf 1152026956 1567436474)) (.spC (.lf 1368647409 1990830996) (.lf 1368647409 1990830996))) (.spT (.spC (.lf 1204809067 1619473241) (.lf 1204809067 1619473241)) (.lf 1431354362 2062266317))) (.spC (.spT (.spC (.lf 1579495496 2476195585) (.lf 1579495496 2476195585)) (.lf 1684795196 2739444834)) (.spT (.lf 1649130440 2549364163) (.lf 1755415354 2816790721)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0a_sub_61_p0 c4_B0a_sub_61_p1)

theorem c4_B0a_bot_s0_4 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 93199053 93199053) (.lf 100816449 103278062)) (.spT (.lf 93132719 93132719) (.lf 100767150 103228763))) (.lf 137392817 137392817)) (.spT (.spC (.spT (.lf 93083220 93083220) (.lf 100748930 103201257)) (.spT (.lf 93048950 93048950) (.lf 100748930 103201257))) (.lf 137618643 137618643))) (.spC (.spT (.spC (.spT (.lf 93028488 93028488) (.lf 100798220 103249194)) (.spT (.lf 93020573 93020573) (.lf 100798220 103249194))) (.lf 137894782 137894782)) (.spT (.spC (.spT (.lf 93024085 93024085) (.lf 100847414 103247768)) (.spT (.lf 93038021 93038021) (.lf 100896680 103297033))) (.lf 138211585 138211585)))) (.spC (.spC (.spT (.spC (.spT (.lf 93061486 93061486) (.lf 100994060 103358667)) (.spT (.lf 93093676 93093676) (.lf 100994060 103408028))) (.lf 138561461 138561461)) (.spT (.spC (.spT (.lf 93133867 93133867) (.lf 101107306 103486320)) (.spT (.lf 93181407 93181407) (.lf 101156699 103535712))) (.lf 138938372 138938372))) (.spC (.spT (.spC (.spT (.lf 93235708 93235708) (.lf 101269979 103646699)) (.spT (.lf 93296234 93296234) (.lf 101418107 103745451))) (.lf 139337471 139337471)) (.spT (.spC (.spT (.lf 93362503 93362503) (.lf 101467966 103793032)) (.spT (.lf 93434073 93434073) (.lf 101566959 103892025))) (.lf 139754831 139754831))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 93510544 93510544) (.lf 101663552 103985498)) (.spT (.lf 93591550 93591550) (.lf 101762833 104084779))) (.lf 140187251 140187251)) (.spT (.spC (.spT (.lf 93676755 93676755) (.lf 101912119 104240660)) (.spT (.lf 93765855 93765855) (.lf 102011642 104340183))) (.lf 140632100 140632100))) (.spC (.spT (.spC (.spT (.lf 93858569 93858569) (.lf 102111532 104468955)) (.spT (.lf 93954638 93954638) (.lf 102261328 104568819))) (.lf 141087203 141087203)) (.spT (.spC (.spT (.lf 94053826 94053826) (.lf 102411003 104684022)) (.spT (.lf 94155915 94155915) (.lf 102511112 104834184))) (.lf 141550753 141550753)))) (.spC (.spC (.spT (.spC (.spT (.lf 94260704 94260704) (.lf 102660652 104963134)) (.spT (.lf 94368007 94368007) (.lf 102761103 105063584))) (.lf 142021240 142021240)) (.spT (.spC (.spT (.lf 94477652 94477652) (.lf 102962004 105220473)) (.spT (.lf 94589481 94589481) (.lf 103062750 105371591))) (.lf 142497400 142497400))) (.spC (.spT (.spC (.spT (.lf 94703348 94703348) (.lf 103213377 105459595)) (.spT (.lf 94819115 94819115) (.lf 103314467 105611231))) (.lf 142978165 142978165)) (.spT (.spC (.spT (.lf 94936656 94936656) (.lf 103479994 105773990)) (.spT (.lf 95055855 95055855) (.lf 103631724 105925720))) (.lf 143462635 143462635)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 172776132 172776132) (.lf 186228123 194953272)) (.spT (.lf 173262138 173262138) (.lf 186866828 195500733))) (.spC (.lf 254035550 270510935) (.lf 254035550 270510935))) (.spT (.spC (.spT (.lf 173792179 173792179) (.lf 187556094 196162691)) (.spT (.lf 174357007 174357007) (.lf 188288378 196803439))) (.spC (.lf 256027986 272537141) (.lf 256027986 272537141)))) (.spC (.spT (.spC (.spT (.lf 174949401 174949401) (.lf 188930795 197490290)) (.spT (.lf 175563665 175563665) (.lf 189669527 198229023))) (.spC (.lf 258282713 274722020) (.lf 258282713 274722020))) (.spT (.spC (.spT (.lf 176195268 176195268) (.lf 190506310 199034874)) (.spT (.lf 176840575 176840575) (.lf 191251567 199780131))) (.spC (.lf 261447182 277041886) (.lf 261447182 277041886))))) (.spC (.spC (.spT (.spC (.spT (.lf 177496651 177496651) (.lf 192002427 200495861)) (.spT (.lf 178161111 178161111) (.lf 192754272 201247706))) (.spC (.lf 263758378 279380417) (.lf 263758378 279380417))) (.spT (.spC (.spT (.lf 178832006 178832006) (.lf 193601756 202063740)) (.spT (.lf 179507738 179507738) (.lf 194360235 202822219))) (.spC (.lf 266085658 282638085) (.lf 266085658 282638085)))) (.spC (.spT (.spC (.spT (.lf 180186991 180186991) (.lf 195216008 203648011)) (.spT (.lf 180868677 180868677) (.lf 195885211 204412814))) (.spC (.lf 268304281 284894184) (.lf 268304281 284894184))) (.spT (.spC (.spT (.lf 181551896 181551896) (.lf 196650811 205148982)) (.spT (.lf 182235899 182235899) (.lf 197421991 205920162))) (.spC (.lf 270541246 287168936) (.lf 270541246 287168936)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 320656116 346813908) (.lf 353066519 385430559)) (.spT (.lf 323772449 349863180) (.lf 356881580 389245619))) (.spC (.lf 484478618 546814640) (.lf 484478618 546814640))) (.spT (.spC (.spT (.lf 326853019 352989507) (.lf 360665400 393141710)) (.spT (.lf 330384830 356810561) (.lf 364562571 396684592))) (.spC (.lf 495478626 558187530) (.lf 495478626 558187530)))) (.spC (.spT (.spC (.spT (.lf 333630813 360129635) (.lf 368144345 400395423)) (.spT (.lf 336908129 363168216) (.lf 371760694 404192589))) (.spC (.lf 503777530 566755856) (.lf 505753128 569225353))) (.spT (.spC (.spT (.lf 340092595 366192635) (.lf 410456581 449749868)) (.spT (.lf 342689957 369465412) (.lf 414484614 453842637))) (.spC (.spT (.lf 480073597 535362387) (.lf 514221092 577544586)) (.lf 516237645 580065278))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 610324879 712602279) (.lf 610324879 712602279)) (.lf 732389855 884543266)) (.spT (.spC (.lf 624798987 727180144) (.lf 624798987 727180144)) (.lf 749758784 903198783))) (.spC (.spT (.lf 850009176 1064113863) (.lf 910470079 1156583480)) (.spT (.lf 871987930 1085762268) (.lf 932062255 1180424841)))) (.spT (.spC (.spT (.lf 639772726 742016095) (.lf 768825594 921866367)) (.spT (.lf 652278080 756759877) (.lf 782733696 939117190))) (.spC (.spT (.lf 890866731 1106922948) (.lf 954233821 1203837321)) (.spT (.lf 910195201 1129331915) (.lf 974937119 1224540618))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1152026956 1567436474) (.lf 1152026956 1567436474)) (.spC (.lf 1368647409 1990830996) (.lf 1368647409 1990830996))) (.spT (.spC (.lf 1204809067 1619473241) (.lf 1204809067 1619473241)) (.lf 1431354362 2062266317))) (.spC (.spT (.spC (.lf 1579495496 2476195585) (.lf 1579495496 2476195585)) (.lf 1684795196 2739444834)) (.spT (.lf 1649130440 2549364163) (.lf 1755415354 2816790721)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true) :=
  ⟨c4_B0a_sub_57, c4_B0a_sub_58, c4_B0a_sub_59, c4_B0a_sub_60, c4_B0a_sub_61, c4_B0a_bot_s0_4⟩
