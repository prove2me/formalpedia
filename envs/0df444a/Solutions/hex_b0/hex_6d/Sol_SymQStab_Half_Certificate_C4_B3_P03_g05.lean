-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P03_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:40:15.963755+00:00
-- url     : https://prove2.me/submissions/cc21d4d7-11c1-4483-a0df-b5bc0afd89c2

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
import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

private theorem c4_B3_sub_79_p0 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41337716 41337716) (.lf 42417858 49438697)) (.spT (.lf 41251146 41251146) (.lf 42355753 49314486))) (.spC (.spT (.lf 41166423 41166423) (.lf 42273107 49231841)) (.spT (.lf 41083508 41083508) (.lf 42211244 49108115)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_79_p1 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41002361 41002361) (.lf 42149501 49025710)) (.spT (.lf 40922945 40922945) (.lf 42108380 48922907))) (.spC (.spT (.lf 40845223 40845223) (.lf 42046738 48820183)) (.spT (.lf 40769160 40769160) (.lf 41985176 48738101)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_79_p2 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40694721 40694721) (.lf 41923990 48615451)) (.spT (.lf 40621873 40621873) (.lf 41883069 48533608))) (.spC (.spT (.lf 40550584 40550584) (.lf 41821846 48431584)) (.spT (.lf 40480821 40480821) (.lf 41781004 48370321)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_79_p3 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40412554 40412554) (.lf 41719841 48268436)) (.spT (.lf 40345753 40345753) (.lf 41679119 48186992))) (.spC (.spT (.lf 40280389 40280389) (.lf 41638437 48105587)) (.spT (.lf 40216434 40216434) (.lf 41577473 48024302)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_79_p4 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40153860 40153860) (.lf 41536338 47921756)) (.spT (.lf 40092641 40092641) (.lf 41495815 47860971))) (.spC (.spT (.lf 40032751 40032751) (.lf 41455321 47780004)) (.spT (.lf 39974164 39974164) (.lf 41414857 47699076)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_79_p5 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39916856 39916856) (.lf 41374452 47638508)) (.spT (.lf 39860803 39860803) (.lf 41334067 47557738))) (.spC (.spT (.lf 39805981 39805981) (.lf 41293722 47497200)) (.spT (.lf 39752368 39752368) (.lf 41253415 47416587)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_79_p6 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39699942 39699942) (.lf 41233537 47356716)) (.spT (.lf 39648682 39648682) (.lf 41193289 47296345))) (.spC (.spT (.lf 39598565 39598565) (.lf 41153081 47215929)) (.spT (.lf 39549572 39549572) (.lf 41112912 47155675)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_79_p7 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39501683 39501683) (.lf 41092798 47095314)) (.spT (.lf 39454879 39454879) (.lf 41052688 47035149))) (.spC (.spT (.lf 39409140 39409140) (.lf 41032633 46975013)) (.spT (.lf 39364448 39364448) (.lf 41012607 46914936)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_79 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41337716 41337716) (.lf 42417858 49438697)) (.spT (.lf 41251146 41251146) (.lf 42355753 49314486))) (.spC (.spT (.lf 41166423 41166423) (.lf 42273107 49231841)) (.spT (.lf 41083508 41083508) (.lf 42211244 49108115)))) (.spC (.spC (.spT (.lf 41002361 41002361) (.lf 42149501 49025710)) (.spT (.lf 40922945 40922945) (.lf 42108380 48922907))) (.spC (.spT (.lf 40845223 40845223) (.lf 42046738 48820183)) (.spT (.lf 40769160 40769160) (.lf 41985176 48738101))))) (.spC (.spC (.spC (.spT (.lf 40694721 40694721) (.lf 41923990 48615451)) (.spT (.lf 40621873 40621873) (.lf 41883069 48533608))) (.spC (.spT (.lf 40550584 40550584) (.lf 41821846 48431584)) (.spT (.lf 40480821 40480821) (.lf 41781004 48370321)))) (.spC (.spC (.spT (.lf 40412554 40412554) (.lf 41719841 48268436)) (.spT (.lf 40345753 40345753) (.lf 41679119 48186992))) (.spC (.spT (.lf 40280389 40280389) (.lf 41638437 48105587)) (.spT (.lf 40216434 40216434) (.lf 41577473 48024302)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40153860 40153860) (.lf 41536338 47921756)) (.spT (.lf 40092641 40092641) (.lf 41495815 47860971))) (.spC (.spT (.lf 40032751 40032751) (.lf 41455321 47780004)) (.spT (.lf 39974164 39974164) (.lf 41414857 47699076)))) (.spC (.spC (.spT (.lf 39916856 39916856) (.lf 41374452 47638508)) (.spT (.lf 39860803 39860803) (.lf 41334067 47557738))) (.spC (.spT (.lf 39805981 39805981) (.lf 41293722 47497200)) (.spT (.lf 39752368 39752368) (.lf 41253415 47416587))))) (.spC (.spC (.spC (.spT (.lf 39699942 39699942) (.lf 41233537 47356716)) (.spT (.lf 39648682 39648682) (.lf 41193289 47296345))) (.spC (.spT (.lf 39598565 39598565) (.lf 41153081 47215929)) (.spT (.lf 39549572 39549572) (.lf 41112912 47155675)))) (.spC (.spC (.spT (.lf 39501683 39501683) (.lf 41092798 47095314)) (.spT (.lf 39454879 39454879) (.lf 41052688 47035149))) (.spC (.spT (.lf 39409140 39409140) (.lf 41032633 46975013)) (.spT (.lf 39364448 39364448) (.lf 41012607 46914936))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) c4_B3_sub_79_p0 c4_B3_sub_79_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) c4_B3_sub_79_p2 c4_B3_sub_79_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) c4_B3_sub_79_p4 c4_B3_sub_79_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) c4_B3_sub_79_p6 c4_B3_sub_79_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41337716 41337716) (.lf 42417858 49438697)) (.spT (.lf 41251146 41251146) (.lf 42355753 49314486))) (.spC (.spT (.lf 41166423 41166423) (.lf 42273107 49231841)) (.spT (.lf 41083508 41083508) (.lf 42211244 49108115)))) (.spC (.spC (.spT (.lf 41002361 41002361) (.lf 42149501 49025710)) (.spT (.lf 40922945 40922945) (.lf 42108380 48922907))) (.spC (.spT (.lf 40845223 40845223) (.lf 42046738 48820183)) (.spT (.lf 40769160 40769160) (.lf 41985176 48738101))))) (.spC (.spC (.spC (.spT (.lf 40694721 40694721) (.lf 41923990 48615451)) (.spT (.lf 40621873 40621873) (.lf 41883069 48533608))) (.spC (.spT (.lf 40550584 40550584) (.lf 41821846 48431584)) (.spT (.lf 40480821 40480821) (.lf 41781004 48370321)))) (.spC (.spC (.spT (.lf 40412554 40412554) (.lf 41719841 48268436)) (.spT (.lf 40345753 40345753) (.lf 41679119 48186992))) (.spC (.spT (.lf 40280389 40280389) (.lf 41638437 48105587)) (.spT (.lf 40216434 40216434) (.lf 41577473 48024302)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40153860 40153860) (.lf 41536338 47921756)) (.spT (.lf 40092641 40092641) (.lf 41495815 47860971))) (.spC (.spT (.lf 40032751 40032751) (.lf 41455321 47780004)) (.spT (.lf 39974164 39974164) (.lf 41414857 47699076)))) (.spC (.spC (.spT (.lf 39916856 39916856) (.lf 41374452 47638508)) (.spT (.lf 39860803 39860803) (.lf 41334067 47557738))) (.spC (.spT (.lf 39805981 39805981) (.lf 41293722 47497200)) (.spT (.lf 39752368 39752368) (.lf 41253415 47416587))))) (.spC (.spC (.spC (.spT (.lf 39699942 39699942) (.lf 41233537 47356716)) (.spT (.lf 39648682 39648682) (.lf 41193289 47296345))) (.spC (.spT (.lf 39598565 39598565) (.lf 41153081 47215929)) (.spT (.lf 39549572 39549572) (.lf 41112912 47155675)))) (.spC (.spC (.spT (.lf 39501683 39501683) (.lf 41092798 47095314)) (.spT (.lf 39454879 39454879) (.lf 41052688 47035149))) (.spC (.spT (.lf 39409140 39409140) (.lf 41032633 46975013)) (.spT (.lf 39364448 39364448) (.lf 41012607 46914936))))))) = true) :=
  c4_B3_sub_79
