-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P04_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:30:46.192099+00:00
-- url     : https://prove2.me/submissions/91e163b4-46e1-4fe7-a3f2-62a74ca8ee6d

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

private theorem c4_B5_sub_111_p0 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46283075 46283075) (.lf 48234542 51624243)) (.spT (.lf 46208522 46208522) (.lf 48163955 51506598))) (.spC (.spT (.lf 46135426 46135426) (.lf 48116943 51412573)) (.spT (.lf 46063770 46063770) (.lf 48069976 51295157)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_111_p1 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45993542 45993542) (.lf 48023056 51201247)) (.spT (.lf 45924727 45924727) (.lf 47976181 51084061))) (.spC (.spT (.lf 45857311 45857311) (.lf 47929352 50990403)) (.spT (.lf 45791282 45791282) (.lf 47882569 50873445)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_111_p2 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45726627 45726627) (.lf 47859074 50779625)) (.spT (.lf 45663333 45663333) (.lf 47812359 50686196))) (.spC (.spT (.lf 45601388 45601388) (.lf 47765713 50592881)) (.spT (.lf 45540781 45540781) (.lf 47742390 50499588)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_111_p3 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45481498 45481498) (.lf 47695823 50406432)) (.spT (.lf 45423531 45423531) (.lf 47672545 50313322))) (.spC (.spT (.lf 45366867 45366867) (.lf 47625990 50220166)) (.spT (.lf 45311495 45311495) (.lf 47602735 50127147)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_111_p4 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45257407 45257407) (.lf 47556493 50034045)) (.spT (.lf 45204590 45204590) (.lf 47533272 49964382))) (.spC (.spT (.lf 45153037 45153037) (.lf 47510073 49871532)) (.spT (.lf 45102736 45102736) (.lf 47486875 49778739)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_111_p5 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45053679 45053679) (.lf 47463779 49709415)) (.spT (.lf 45005858 45005858) (.lf 47440614 49639922))) (.spC (.spT (.lf 44959262 44959262) (.lf 47417450 49547299)) (.spT (.lf 44913885 44913885) (.lf 47394308 49477873)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_111_p6 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44869716 44869716) (.lf 47371223 49408854)) (.spT (.lf 44826750 44826750) (.lf 47348104 49316377))) (.spC (.spT (.lf 44784977 44784977) (.lf 47324984 49247009)) (.spT (.lf 44744391 44744391) (.lf 47301876 49177685)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_111_p7 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44704984 44704984) (.lf 47301876 49108406)) (.spT (.lf 44666749 44666749) (.lf 47278791 49039150))) (.spC (.spT (.lf 44629679 44629679) (.lf 47255717 48969950)) (.spT (.lf 44593768 44593768) (.lf 47255717 48900728)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_111 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 46283075 46283075) (.lf 48234542 51624243)) (.spT (.lf 46208522 46208522) (.lf 48163955 51506598))) (.spC (.spT (.lf 46135426 46135426) (.lf 48116943 51412573)) (.spT (.lf 46063770 46063770) (.lf 48069976 51295157)))) (.spC (.spC (.spT (.lf 45993542 45993542) (.lf 48023056 51201247)) (.spT (.lf 45924727 45924727) (.lf 47976181 51084061))) (.spC (.spT (.lf 45857311 45857311) (.lf 47929352 50990403)) (.spT (.lf 45791282 45791282) (.lf 47882569 50873445))))) (.spC (.spC (.spC (.spT (.lf 45726627 45726627) (.lf 47859074 50779625)) (.spT (.lf 45663333 45663333) (.lf 47812359 50686196))) (.spC (.spT (.lf 45601388 45601388) (.lf 47765713 50592881)) (.spT (.lf 45540781 45540781) (.lf 47742390 50499588)))) (.spC (.spC (.spT (.lf 45481498 45481498) (.lf 47695823 50406432)) (.spT (.lf 45423531 45423531) (.lf 47672545 50313322))) (.spC (.spT (.lf 45366867 45366867) (.lf 47625990 50220166)) (.spT (.lf 45311495 45311495) (.lf 47602735 50127147)))))) (.spC (.spC (.spC (.spC (.spT (.lf 45257407 45257407) (.lf 47556493 50034045)) (.spT (.lf 45204590 45204590) (.lf 47533272 49964382))) (.spC (.spT (.lf 45153037 45153037) (.lf 47510073 49871532)) (.spT (.lf 45102736 45102736) (.lf 47486875 49778739)))) (.spC (.spC (.spT (.lf 45053679 45053679) (.lf 47463779 49709415)) (.spT (.lf 45005858 45005858) (.lf 47440614 49639922))) (.spC (.spT (.lf 44959262 44959262) (.lf 47417450 49547299)) (.spT (.lf 44913885 44913885) (.lf 47394308 49477873))))) (.spC (.spC (.spC (.spT (.lf 44869716 44869716) (.lf 47371223 49408854)) (.spT (.lf 44826750 44826750) (.lf 47348104 49316377))) (.spC (.spT (.lf 44784977 44784977) (.lf 47324984 49247009)) (.spT (.lf 44744391 44744391) (.lf 47301876 49177685)))) (.spC (.spC (.spT (.lf 44704984 44704984) (.lf 47301876 49108406)) (.spT (.lf 44666749 44666749) (.lf 47278791 49039150))) (.spC (.spT (.lf 44629679 44629679) (.lf 47255717 48969950)) (.spT (.lf 44593768 44593768) (.lf 47255717 48900728))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B5_sub_111_p0 c4_B5_sub_111_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B5_sub_111_p2 c4_B5_sub_111_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B5_sub_111_p4 c4_B5_sub_111_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B5_sub_111_p6 c4_B5_sub_111_p7)))

private theorem c4_B5_sub_112_p0 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44559010 44559010) (.lf 47234913 48836807)) (.spT (.lf 44525398 44525398) (.lf 47234913 48790679))) (.spC (.spT (.lf 44492927 44492927) (.lf 47211861 48721533)) (.spT (.lf 44461590 44461590) (.lf 47211861 48652375)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_112_p1 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44431383 44431383) (.lf 47211861 48606269)) (.spT (.lf 44402300 44402300) (.lf 47188808 48537111))) (.spC (.spT (.lf 44374336 44374336) (.lf 47188808 48491006)) (.spT (.lf 44347486 44347486) (.lf 47188808 48421848)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_112_p2 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44321746 44321746) (.lf 47188786 48375574)) (.spT (.lf 44297111 44297111) (.lf 47188786 48329491))) (.spC (.spT (.lf 44273577 44273577) (.lf 47188786 48283453)) (.spT (.lf 44251140 44251140) (.lf 47188786 48214329)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_112_p3 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44229796 44229796) (.lf 47188763 48168347)) (.spT (.lf 44209541 44209541) (.lf 47188763 48122264))) (.spC (.spT (.lf 44190373 44190373) (.lf 47188763 48076148)) (.spT (.lf 44172287 44172287) (.lf 47211816 48030043)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_112_p4 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44155281 44155281) (.lf 47211759 47983430)) (.spT (.lf 44139351 44139351) (.lf 47211759 47937325))) (.spC (.spT (.lf 44124496 44124496) (.lf 47234823 47914250)) (.spT (.lf 44110712 44110712) (.lf 47234823 47868122)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_112_p5 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44097997 44097997) (.lf 47257876 47822095)) (.spT (.lf 44086350 44086350) (.lf 47257876 47799020))) (.spC (.spT (.lf 44075767 44075767) (.lf 47280929 47752893)) (.spT (.lf 44066248 44066248) (.lf 47304026 47729795)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_112_p6 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44057791 44057791) (.lf 47304026 47683577)) (.spT (.lf 44050393 44050393) (.lf 47327124 47660479))) (.spC (.spT (.lf 44044055 44044055) (.lf 47350267 47614239)) (.spT (.lf 44038775 44038775) (.lf 47373387 47591118)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_112_p7 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44034552 44034552) (.lf 47396541 47567942)) (.spT (.lf 44031385 44031385) (.lf 47396541 47521656))) (.spC (.spT (.lf 44029275 44029275) (.lf 47419684 47498490)) (.spT (.lf 44028219 44028219) (.lf 47442850 47475325)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_112 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 44559010 44559010) (.lf 47234913 48836807)) (.spT (.lf 44525398 44525398) (.lf 47234913 48790679))) (.spC (.spT (.lf 44492927 44492927) (.lf 47211861 48721533)) (.spT (.lf 44461590 44461590) (.lf 47211861 48652375)))) (.spC (.spC (.spT (.lf 44431383 44431383) (.lf 47211861 48606269)) (.spT (.lf 44402300 44402300) (.lf 47188808 48537111))) (.spC (.spT (.lf 44374336 44374336) (.lf 47188808 48491006)) (.spT (.lf 44347486 44347486) (.lf 47188808 48421848))))) (.spC (.spC (.spC (.spT (.lf 44321746 44321746) (.lf 47188786 48375574)) (.spT (.lf 44297111 44297111) (.lf 47188786 48329491))) (.spC (.spT (.lf 44273577 44273577) (.lf 47188786 48283453)) (.spT (.lf 44251140 44251140) (.lf 47188786 48214329)))) (.spC (.spC (.spT (.lf 44229796 44229796) (.lf 47188763 48168347)) (.spT (.lf 44209541 44209541) (.lf 47188763 48122264))) (.spC (.spT (.lf 44190373 44190373) (.lf 47188763 48076148)) (.spT (.lf 44172287 44172287) (.lf 47211816 48030043)))))) (.spC (.spC (.spC (.spC (.spT (.lf 44155281 44155281) (.lf 47211759 47983430)) (.spT (.lf 44139351 44139351) (.lf 47211759 47937325))) (.spC (.spT (.lf 44124496 44124496) (.lf 47234823 47914250)) (.spT (.lf 44110712 44110712) (.lf 47234823 47868122)))) (.spC (.spC (.spT (.lf 44097997 44097997) (.lf 47257876 47822095)) (.spT (.lf 44086350 44086350) (.lf 47257876 47799020))) (.spC (.spT (.lf 44075767 44075767) (.lf 47280929 47752893)) (.spT (.lf 44066248 44066248) (.lf 47304026 47729795))))) (.spC (.spC (.spC (.spT (.lf 44057791 44057791) (.lf 47304026 47683577)) (.spT (.lf 44050393 44050393) (.lf 47327124 47660479))) (.spC (.spT (.lf 44044055 44044055) (.lf 47350267 47614239)) (.spT (.lf 44038775 44038775) (.lf 47373387 47591118)))) (.spC (.spC (.spT (.lf 44034552 44034552) (.lf 47396541 47567942)) (.spT (.lf 44031385 44031385) (.lf 47396541 47521656))) (.spC (.spT (.lf 44029275 44029275) (.lf 47419684 47498490)) (.spT (.lf 44028219 44028219) (.lf 47442850 47475325))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B5_sub_112_p0 c4_B5_sub_112_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B5_sub_112_p2 c4_B5_sub_112_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B5_sub_112_p4 c4_B5_sub_112_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B5_sub_112_p6 c4_B5_sub_112_p7)))

private theorem c4_B5_sub_113_p0 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 76635465 76635465) (.lf 81687119 87478039)) (.spT (.lf 76393196 76393196) (.lf 81527574 87079176))) (.spC (.spT (.lf 76160434 76160434) (.lf 81369193 86762026)) (.spT (.lf 75936995 75936995) (.lf 81210424 86365103)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_113_p1 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 75722704 75722704) (.lf 81051499 86046943)) (.spT (.lf 75517396 75517396) (.lf 80932887 85730645))) (.spC (.spT (.lf 75320914 75320914) (.lf 80814371 85414578)) (.spT (.lf 75133109 75133109) (.lf 80696049 85099051)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_113_p2 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 74953840 74953840) (.lf 80617697 84783576)) (.spT (.lf 74782972 74782972) (.lf 80499662 84468816))) (.spC (.spT (.lf 74620381 74620381) (.lf 80421260 84233456)) (.spT (.lf 74465947 74465947) (.lf 80342762 83958713)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_113_p3 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 74319558 74319558) (.lf 80264436 83724099)) (.spT (.lf 74181109 74181109) (.lf 80225244 83488949))) (.spC (.spT (.lf 74050500 74050500) (.lf 80146976 83214952)) (.spT (.lf 73927638 73927638) (.lf 80107841 82980146)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_113_p4 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 73812437 73812437) (.lf 80072403 82792121)) (.spT (.lf 73704815 73704815) (.lf 80033325 82557649))) (.spC (.spT (.lf 73604698 73604698) (.lf 80033325 82362255)) (.spT (.lf 73512015 73512015) (.lf 79994246 82166861)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_113_p5 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 73426703 73426703) (.lf 79994246 82010489)) (.spT (.lf 73348703 73348703) (.lf 79994246 81815190))) (.spC (.spT (.lf 73277962 73277962) (.lf 79994246 81658837)) (.spT (.lf 73214431 73214431) (.lf 80033325 81502522)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_113_p6 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 73158066 73158066) (.lf 80032563 81348264)) (.spT (.lf 73108830 73108830) (.lf 80110719 81191950))) (.spC (.spT (.lf 73066689 73066689) (.lf 80110777 81074562)) (.spT (.lf 73031615 73031615) (.lf 80189048 80957155)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_113_p7 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 73003584 73003584) (.lf 80228299 80839442)) (.spT (.lf 72982577 72982577) (.lf 80306685 80721862))) (.spC (.spT (.lf 72968580 72968580) (.lf 80345878 80604130)) (.spT (.lf 72961584 72961584) (.lf 80424418 80525590)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_113 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 76635465 76635465) (.lf 81687119 87478039)) (.spT (.lf 76393196 76393196) (.lf 81527574 87079176))) (.spC (.spT (.lf 76160434 76160434) (.lf 81369193 86762026)) (.spT (.lf 75936995 75936995) (.lf 81210424 86365103)))) (.spC (.spC (.spT (.lf 75722704 75722704) (.lf 81051499 86046943)) (.spT (.lf 75517396 75517396) (.lf 80932887 85730645))) (.spC (.spT (.lf 75320914 75320914) (.lf 80814371 85414578)) (.spT (.lf 75133109 75133109) (.lf 80696049 85099051))))) (.spC (.spC (.spC (.spT (.lf 74953840 74953840) (.lf 80617697 84783576)) (.spT (.lf 74782972 74782972) (.lf 80499662 84468816))) (.spC (.spT (.lf 74620381 74620381) (.lf 80421260 84233456)) (.spT (.lf 74465947 74465947) (.lf 80342762 83958713)))) (.spC (.spC (.spT (.lf 74319558 74319558) (.lf 80264436 83724099)) (.spT (.lf 74181109 74181109) (.lf 80225244 83488949))) (.spC (.spT (.lf 74050500 74050500) (.lf 80146976 83214952)) (.spT (.lf 73927638 73927638) (.lf 80107841 82980146)))))) (.spC (.spC (.spC (.spC (.spT (.lf 73812437 73812437) (.lf 80072403 82792121)) (.spT (.lf 73704815 73704815) (.lf 80033325 82557649))) (.spC (.spT (.lf 73604698 73604698) (.lf 80033325 82362255)) (.spT (.lf 73512015 73512015) (.lf 79994246 82166861)))) (.spC (.spC (.spT (.lf 73426703 73426703) (.lf 79994246 82010489)) (.spT (.lf 73348703 73348703) (.lf 79994246 81815190))) (.spC (.spT (.lf 73277962 73277962) (.lf 79994246 81658837)) (.spT (.lf 73214431 73214431) (.lf 80033325 81502522))))) (.spC (.spC (.spC (.spT (.lf 73158066 73158066) (.lf 80032563 81348264)) (.spT (.lf 73108830 73108830) (.lf 80110719 81191950))) (.spC (.spT (.lf 73066689 73066689) (.lf 80110777 81074562)) (.spT (.lf 73031615 73031615) (.lf 80189048 80957155)))) (.spC (.spC (.spT (.lf 73003584 73003584) (.lf 80228299 80839442)) (.spT (.lf 72982577 72982577) (.lf 80306685 80721862))) (.spC (.spT (.lf 72968580 72968580) (.lf 80345878 80604130)) (.spT (.lf 72961584 72961584) (.lf 80424418 80525590))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B5_sub_113_p0 c4_B5_sub_113_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B5_sub_113_p2 c4_B5_sub_113_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B5_sub_113_p4 c4_B5_sub_113_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B5_sub_113_p6 c4_B5_sub_113_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 46283075 46283075) (.lf 48234542 51624243)) (.spT (.lf 46208522 46208522) (.lf 48163955 51506598))) (.spC (.spT (.lf 46135426 46135426) (.lf 48116943 51412573)) (.spT (.lf 46063770 46063770) (.lf 48069976 51295157)))) (.spC (.spC (.spT (.lf 45993542 45993542) (.lf 48023056 51201247)) (.spT (.lf 45924727 45924727) (.lf 47976181 51084061))) (.spC (.spT (.lf 45857311 45857311) (.lf 47929352 50990403)) (.spT (.lf 45791282 45791282) (.lf 47882569 50873445))))) (.spC (.spC (.spC (.spT (.lf 45726627 45726627) (.lf 47859074 50779625)) (.spT (.lf 45663333 45663333) (.lf 47812359 50686196))) (.spC (.spT (.lf 45601388 45601388) (.lf 47765713 50592881)) (.spT (.lf 45540781 45540781) (.lf 47742390 50499588)))) (.spC (.spC (.spT (.lf 45481498 45481498) (.lf 47695823 50406432)) (.spT (.lf 45423531 45423531) (.lf 47672545 50313322))) (.spC (.spT (.lf 45366867 45366867) (.lf 47625990 50220166)) (.spT (.lf 45311495 45311495) (.lf 47602735 50127147)))))) (.spC (.spC (.spC (.spC (.spT (.lf 45257407 45257407) (.lf 47556493 50034045)) (.spT (.lf 45204590 45204590) (.lf 47533272 49964382))) (.spC (.spT (.lf 45153037 45153037) (.lf 47510073 49871532)) (.spT (.lf 45102736 45102736) (.lf 47486875 49778739)))) (.spC (.spC (.spT (.lf 45053679 45053679) (.lf 47463779 49709415)) (.spT (.lf 45005858 45005858) (.lf 47440614 49639922))) (.spC (.spT (.lf 44959262 44959262) (.lf 47417450 49547299)) (.spT (.lf 44913885 44913885) (.lf 47394308 49477873))))) (.spC (.spC (.spC (.spT (.lf 44869716 44869716) (.lf 47371223 49408854)) (.spT (.lf 44826750 44826750) (.lf 47348104 49316377))) (.spC (.spT (.lf 44784977 44784977) (.lf 47324984 49247009)) (.spT (.lf 44744391 44744391) (.lf 47301876 49177685)))) (.spC (.spC (.spT (.lf 44704984 44704984) (.lf 47301876 49108406)) (.spT (.lf 44666749 44666749) (.lf 47278791 49039150))) (.spC (.spT (.lf 44629679 44629679) (.lf 47255717 48969950)) (.spT (.lf 44593768 44593768) (.lf 47255717 48900728))))))) = true) ∧
    (evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 44559010 44559010) (.lf 47234913 48836807)) (.spT (.lf 44525398 44525398) (.lf 47234913 48790679))) (.spC (.spT (.lf 44492927 44492927) (.lf 47211861 48721533)) (.spT (.lf 44461590 44461590) (.lf 47211861 48652375)))) (.spC (.spC (.spT (.lf 44431383 44431383) (.lf 47211861 48606269)) (.spT (.lf 44402300 44402300) (.lf 47188808 48537111))) (.spC (.spT (.lf 44374336 44374336) (.lf 47188808 48491006)) (.spT (.lf 44347486 44347486) (.lf 47188808 48421848))))) (.spC (.spC (.spC (.spT (.lf 44321746 44321746) (.lf 47188786 48375574)) (.spT (.lf 44297111 44297111) (.lf 47188786 48329491))) (.spC (.spT (.lf 44273577 44273577) (.lf 47188786 48283453)) (.spT (.lf 44251140 44251140) (.lf 47188786 48214329)))) (.spC (.spC (.spT (.lf 44229796 44229796) (.lf 47188763 48168347)) (.spT (.lf 44209541 44209541) (.lf 47188763 48122264))) (.spC (.spT (.lf 44190373 44190373) (.lf 47188763 48076148)) (.spT (.lf 44172287 44172287) (.lf 47211816 48030043)))))) (.spC (.spC (.spC (.spC (.spT (.lf 44155281 44155281) (.lf 47211759 47983430)) (.spT (.lf 44139351 44139351) (.lf 47211759 47937325))) (.spC (.spT (.lf 44124496 44124496) (.lf 47234823 47914250)) (.spT (.lf 44110712 44110712) (.lf 47234823 47868122)))) (.spC (.spC (.spT (.lf 44097997 44097997) (.lf 47257876 47822095)) (.spT (.lf 44086350 44086350) (.lf 47257876 47799020))) (.spC (.spT (.lf 44075767 44075767) (.lf 47280929 47752893)) (.spT (.lf 44066248 44066248) (.lf 47304026 47729795))))) (.spC (.spC (.spC (.spT (.lf 44057791 44057791) (.lf 47304026 47683577)) (.spT (.lf 44050393 44050393) (.lf 47327124 47660479))) (.spC (.spT (.lf 44044055 44044055) (.lf 47350267 47614239)) (.spT (.lf 44038775 44038775) (.lf 47373387 47591118)))) (.spC (.spC (.spT (.lf 44034552 44034552) (.lf 47396541 47567942)) (.spT (.lf 44031385 44031385) (.lf 47396541 47521656))) (.spC (.spT (.lf 44029275 44029275) (.lf 47419684 47498490)) (.spT (.lf 44028219 44028219) (.lf 47442850 47475325))))))) = true) ∧
    (evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 76635465 76635465) (.lf 81687119 87478039)) (.spT (.lf 76393196 76393196) (.lf 81527574 87079176))) (.spC (.spT (.lf 76160434 76160434) (.lf 81369193 86762026)) (.spT (.lf 75936995 75936995) (.lf 81210424 86365103)))) (.spC (.spC (.spT (.lf 75722704 75722704) (.lf 81051499 86046943)) (.spT (.lf 75517396 75517396) (.lf 80932887 85730645))) (.spC (.spT (.lf 75320914 75320914) (.lf 80814371 85414578)) (.spT (.lf 75133109 75133109) (.lf 80696049 85099051))))) (.spC (.spC (.spC (.spT (.lf 74953840 74953840) (.lf 80617697 84783576)) (.spT (.lf 74782972 74782972) (.lf 80499662 84468816))) (.spC (.spT (.lf 74620381 74620381) (.lf 80421260 84233456)) (.spT (.lf 74465947 74465947) (.lf 80342762 83958713)))) (.spC (.spC (.spT (.lf 74319558 74319558) (.lf 80264436 83724099)) (.spT (.lf 74181109 74181109) (.lf 80225244 83488949))) (.spC (.spT (.lf 74050500 74050500) (.lf 80146976 83214952)) (.spT (.lf 73927638 73927638) (.lf 80107841 82980146)))))) (.spC (.spC (.spC (.spC (.spT (.lf 73812437 73812437) (.lf 80072403 82792121)) (.spT (.lf 73704815 73704815) (.lf 80033325 82557649))) (.spC (.spT (.lf 73604698 73604698) (.lf 80033325 82362255)) (.spT (.lf 73512015 73512015) (.lf 79994246 82166861)))) (.spC (.spC (.spT (.lf 73426703 73426703) (.lf 79994246 82010489)) (.spT (.lf 73348703 73348703) (.lf 79994246 81815190))) (.spC (.spT (.lf 73277962 73277962) (.lf 79994246 81658837)) (.spT (.lf 73214431 73214431) (.lf 80033325 81502522))))) (.spC (.spC (.spC (.spT (.lf 73158066 73158066) (.lf 80032563 81348264)) (.spT (.lf 73108830 73108830) (.lf 80110719 81191950))) (.spC (.spT (.lf 73066689 73066689) (.lf 80110777 81074562)) (.spT (.lf 73031615 73031615) (.lf 80189048 80957155)))) (.spC (.spC (.spT (.lf 73003584 73003584) (.lf 80228299 80839442)) (.spT (.lf 72982577 72982577) (.lf 80306685 80721862))) (.spC (.spT (.lf 72968580 72968580) (.lf 80345878 80604130)) (.spT (.lf 72961584 72961584) (.lf 80424418 80525590))))))) = true) :=
  ⟨c4_B5_sub_111, c4_B5_sub_112, c4_B5_sub_113⟩
