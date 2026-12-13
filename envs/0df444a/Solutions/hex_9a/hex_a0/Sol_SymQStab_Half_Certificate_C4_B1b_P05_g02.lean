-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P05_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:46:09.593367+00:00
-- url     : https://prove2.me/submissions/26a8b0a3-c29c-4520-ae07-f50be59b890d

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

private theorem c4_B1b_sub_98_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16269268 16269268) (.lf 21332393 21332393)) (.spT (.lf 16234488 16234488) (.lf 21297494 21297494))) (.spC (.spT (.lf 26395519 26395519) (.lf 27737189 29893423)) (.spT (.lf 26360500 26360500) (.lf 27710128 29852832)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_98_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16199967 16199967) (.lf 21262880 21262880)) (.spT (.lf 15495332 16708495) (.lf 21228549 21228549))) (.spC (.spT (.lf 26325793 26325793) (.lf 27683067 29815997)) (.spT (.lf 26291396 26291396) (.lf 27656073 29775505)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_98_p2 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15473764 16618159) (.lf 21194498 21194498)) (.spT (.lf 15443483 16640630) (.lf 21160724 21160724))) (.spC (.spT (.lf 26257305 26257305) (.lf 27615343 29733670)) (.spT (.lf 26223517 26223517) (.lf 27588428 29706754)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_98_p3 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15413423 16553819) (.lf 21127224 21127224)) (.spT (.lf 15383230 16506549) (.lf 21093996 21093996))) (.spC (.spT (.lf 26190029 26190029) (.lf 27561433 29675133)) (.spT (.lf 26156838 26156838) (.lf 27534597 29621459)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_98_p4 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15368382 16476549) (.lf 21061037 21061037)) (.spT (.lf 15353329 16461701) (.lf 21028343 21028343))) (.spC (.spT (.lf 26123941 26123941) (.lf 27502430 29588048)) (.spT (.lf 26091334 26091334) (.lf 27475586 29561203)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_98_p5 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15314782 16419847) (.lf 20995913 20995913)) (.spT (.lf 15292359 16397729) (.lf 20963743 20963743))) (.spC (.spT (.lf 26059016 26059016) (.lf 27448767 29524963)) (.spT (.lf 26026983 26026983) (.lf 27421975 29484774)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_98_p6 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15262564 16360809) (.lf 20931831 20931831)) (.spT (.lf 15232754 16340037) (.lf 20900175 20900175))) (.spC (.spT (.lf 25995232 25995232) (.lf 27381890 29443602)) (.spT (.lf 25963760 25963760) (.lf 27355176 29416888)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_98_p7 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15209730 16304714) (.lf 20868772 20868772)) (.spT (.lf 15187471 16274163) (.lf 20837619 20837619))) (.spC (.spT (.lf 25932566 25932566) (.lf 27328462 29375268)) (.spT (.lf 25901645 25901645) (.lf 27301800 29348606)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_98 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16269268 16269268) (.lf 21332393 21332393)) (.spT (.lf 16234488 16234488) (.lf 21297494 21297494))) (.spC (.spT (.lf 26395519 26395519) (.lf 27737189 29893423)) (.spT (.lf 26360500 26360500) (.lf 27710128 29852832)))) (.spT (.spC (.spT (.lf 16199967 16199967) (.lf 21262880 21262880)) (.spT (.lf 15495332 16708495) (.lf 21228549 21228549))) (.spC (.spT (.lf 26325793 26325793) (.lf 27683067 29815997)) (.spT (.lf 26291396 26291396) (.lf 27656073 29775505))))) (.spC (.spT (.spC (.spT (.lf 15473764 16618159) (.lf 21194498 21194498)) (.spT (.lf 15443483 16640630) (.lf 21160724 21160724))) (.spC (.spT (.lf 26257305 26257305) (.lf 27615343 29733670)) (.spT (.lf 26223517 26223517) (.lf 27588428 29706754)))) (.spT (.spC (.spT (.lf 15413423 16553819) (.lf 21127224 21127224)) (.spT (.lf 15383230 16506549) (.lf 21093996 21093996))) (.spC (.spT (.lf 26190029 26190029) (.lf 27561433 29675133)) (.spT (.lf 26156838 26156838) (.lf 27534597 29621459)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15368382 16476549) (.lf 21061037 21061037)) (.spT (.lf 15353329 16461701) (.lf 21028343 21028343))) (.spC (.spT (.lf 26123941 26123941) (.lf 27502430 29588048)) (.spT (.lf 26091334 26091334) (.lf 27475586 29561203)))) (.spT (.spC (.spT (.lf 15314782 16419847) (.lf 20995913 20995913)) (.spT (.lf 15292359 16397729) (.lf 20963743 20963743))) (.spC (.spT (.lf 26059016 26059016) (.lf 27448767 29524963)) (.spT (.lf 26026983 26026983) (.lf 27421975 29484774))))) (.spC (.spT (.spC (.spT (.lf 15262564 16360809) (.lf 20931831 20931831)) (.spT (.lf 15232754 16340037) (.lf 20900175 20900175))) (.spC (.spT (.lf 25995232 25995232) (.lf 27381890 29443602)) (.spT (.lf 25963760 25963760) (.lf 27355176 29416888)))) (.spT (.spC (.spT (.lf 15209730 16304714) (.lf 20868772 20868772)) (.spT (.lf 15187471 16274163) (.lf 20837619 20837619))) (.spC (.spT (.lf 25932566 25932566) (.lf 27328462 29375268)) (.spT (.lf 25901645 25901645) (.lf 27301800 29348606))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) c4_B1b_sub_98_p0 c4_B1b_sub_98_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) c4_B1b_sub_98_p2 c4_B1b_sub_98_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) c4_B1b_sub_98_p4 c4_B1b_sub_98_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) c4_B1b_sub_98_p6 c4_B1b_sub_98_p7)))

private theorem c4_B1b_sub_99_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15160022 16246123) (.lf 20806714 20806714)) (.spT (.lf 15137826 16215658) (.lf 20776054 20776054))) (.spC (.spT (.lf 25870995 25870995) (.lf 27282943 29314206)) (.spT (.lf 25840614 25840614) (.lf 27256312 29287576)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_99_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15108318 16186708) (.lf 20745638 20745638)) (.spT (.lf 15025267 16155063) (.lf 20715462 20715462))) (.spC (.spT (.lf 25810499 25810499) (.lf 27220237 29246616)) (.spT (.lf 25780648 25780648) (.lf 27193642 29206723)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_99_p2 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14995108 16064862) (.lf 20685525 20685525)) (.spT (.lf 14973175 16034720) (.lf 20655824 20655824))) (.spC (.spT (.lf 25751057 25751057) (.lf 27167125 29181849)) (.spT (.lf 25721725 25721725) (.lf 27140581 29142034)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_99_p3 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14951256 16009054) (.lf 20626357 20626357)) (.spT (.lf 14929365 15978971) (.lf 20597121 20597121))) (.spC (.spT (.lf 25692649 25692649) (.lf 27110337 29119553)) (.spT (.lf 25663826 25663826) (.lf 27097113 29093104)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_99_p4 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14900063 15950272) (.lf 20568114 20568114)) (.spT (.lf 14878237 15920277) (.lf 20539335 20539335))) (.spC (.spT (.lf 25635254 25635254) (.lf 27074092 29055893)) (.spT (.lf 25606931 25606931) (.lf 27047679 29029480)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_99_p5 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14856468 15894780) (.lf 20510781 20510781)) (.spT (.lf 14827423 15866131) (.lf 20482449 20482449))) (.spC (.spT (.lf 25578854 25578854) (.lf 27021265 28993886)) (.spT (.lf 25551021 25551021) (.lf 26994903 28967523)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_99_p6 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 14813042 15844561) (.lf 14791343 15844561)) (.lf 20454339 20454339)) (.spT (.spC (.lf 14798562 15821853) (.lf 14769658 15814628)) (.lf 20426447 20426447))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_99_p7 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25523430 25523430) (.lf 26975895 28930609)) (.spT (.lf 25496078 25496078) (.lf 26949526 28904240))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_99_p8 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219388160849338888941985595392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14068109 14068109) (.lf 14753314 15804071)) (.spT (.lf 14053968 14053968) (.lf 14738892 15782438))) (.lf 20398772 20398772)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_99_p9 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219388160849338888941985595392, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14039875 14039875) (.lf 14731745 15773148)) (.spT (.lf 14025828 14025828) (.lf 14710133 15751536))) (.lf 20371311 20371311)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_99_p10 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25468963 25468963) (.lf 26923259 28868887)) (.spT (.lf 25442083 25442083) (.lf 26896942 28842569))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_99 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15160022 16246123) (.lf 20806714 20806714)) (.spT (.lf 15137826 16215658) (.lf 20776054 20776054))) (.spC (.spT (.lf 25870995 25870995) (.lf 27282943 29314206)) (.spT (.lf 25840614 25840614) (.lf 27256312 29287576)))) (.spT (.spC (.spT (.lf 15108318 16186708) (.lf 20745638 20745638)) (.spT (.lf 15025267 16155063) (.lf 20715462 20715462))) (.spC (.spT (.lf 25810499 25810499) (.lf 27220237 29246616)) (.spT (.lf 25780648 25780648) (.lf 27193642 29206723))))) (.spC (.spT (.spC (.spT (.lf 14995108 16064862) (.lf 20685525 20685525)) (.spT (.lf 14973175 16034720) (.lf 20655824 20655824))) (.spC (.spT (.lf 25751057 25751057) (.lf 27167125 29181849)) (.spT (.lf 25721725 25721725) (.lf 27140581 29142034)))) (.spT (.spC (.spT (.lf 14951256 16009054) (.lf 20626357 20626357)) (.spT (.lf 14929365 15978971) (.lf 20597121 20597121))) (.spC (.spT (.lf 25692649 25692649) (.lf 27110337 29119553)) (.spT (.lf 25663826 25663826) (.lf 27097113 29093104)))))) (.spC (.spC (.spT (.spC (.spT (.lf 14900063 15950272) (.lf 20568114 20568114)) (.spT (.lf 14878237 15920277) (.lf 20539335 20539335))) (.spC (.spT (.lf 25635254 25635254) (.lf 27074092 29055893)) (.spT (.lf 25606931 25606931) (.lf 27047679 29029480)))) (.spT (.spC (.spT (.lf 14856468 15894780) (.lf 20510781 20510781)) (.spT (.lf 14827423 15866131) (.lf 20482449 20482449))) (.spC (.spT (.lf 25578854 25578854) (.lf 27021265 28993886)) (.spT (.lf 25551021 25551021) (.lf 26994903 28967523))))) (.spC (.spT (.spC (.spT (.spC (.lf 14813042 15844561) (.lf 14791343 15844561)) (.lf 20454339 20454339)) (.spT (.spC (.lf 14798562 15821853) (.lf 14769658 15814628)) (.lf 20426447 20426447))) (.spC (.spT (.lf 25523430 25523430) (.lf 26975895 28930609)) (.spT (.lf 25496078 25496078) (.lf 26949526 28904240)))) (.spT (.spC (.spT (.spC (.spT (.lf 14068109 14068109) (.lf 14753314 15804071)) (.spT (.lf 14053968 14053968) (.lf 14738892 15782438))) (.lf 20398772 20398772)) (.spT (.spC (.spT (.lf 14039875 14039875) (.lf 14731745 15773148)) (.spT (.lf 14025828 14025828) (.lf 14710133 15751536))) (.lf 20371311 20371311))) (.spC (.spT (.lf 25468963 25468963) (.lf 26923259 28868887)) (.spT (.lf 25442083 25442083) (.lf 26896942 28842569))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) c4_B1b_sub_99_p0 c4_B1b_sub_99_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) c4_B1b_sub_99_p2 c4_B1b_sub_99_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) c4_B1b_sub_99_p4 c4_B1b_sub_99_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1b_sub_99_p6 c4_B1b_sub_99_p7) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219388160849338888941985595392, 0, true⟩) (by decide +kernel) c4_B1b_sub_99_p8 c4_B1b_sub_99_p9) c4_B1b_sub_99_p10))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16269268 16269268) (.lf 21332393 21332393)) (.spT (.lf 16234488 16234488) (.lf 21297494 21297494))) (.spC (.spT (.lf 26395519 26395519) (.lf 27737189 29893423)) (.spT (.lf 26360500 26360500) (.lf 27710128 29852832)))) (.spT (.spC (.spT (.lf 16199967 16199967) (.lf 21262880 21262880)) (.spT (.lf 15495332 16708495) (.lf 21228549 21228549))) (.spC (.spT (.lf 26325793 26325793) (.lf 27683067 29815997)) (.spT (.lf 26291396 26291396) (.lf 27656073 29775505))))) (.spC (.spT (.spC (.spT (.lf 15473764 16618159) (.lf 21194498 21194498)) (.spT (.lf 15443483 16640630) (.lf 21160724 21160724))) (.spC (.spT (.lf 26257305 26257305) (.lf 27615343 29733670)) (.spT (.lf 26223517 26223517) (.lf 27588428 29706754)))) (.spT (.spC (.spT (.lf 15413423 16553819) (.lf 21127224 21127224)) (.spT (.lf 15383230 16506549) (.lf 21093996 21093996))) (.spC (.spT (.lf 26190029 26190029) (.lf 27561433 29675133)) (.spT (.lf 26156838 26156838) (.lf 27534597 29621459)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15368382 16476549) (.lf 21061037 21061037)) (.spT (.lf 15353329 16461701) (.lf 21028343 21028343))) (.spC (.spT (.lf 26123941 26123941) (.lf 27502430 29588048)) (.spT (.lf 26091334 26091334) (.lf 27475586 29561203)))) (.spT (.spC (.spT (.lf 15314782 16419847) (.lf 20995913 20995913)) (.spT (.lf 15292359 16397729) (.lf 20963743 20963743))) (.spC (.spT (.lf 26059016 26059016) (.lf 27448767 29524963)) (.spT (.lf 26026983 26026983) (.lf 27421975 29484774))))) (.spC (.spT (.spC (.spT (.lf 15262564 16360809) (.lf 20931831 20931831)) (.spT (.lf 15232754 16340037) (.lf 20900175 20900175))) (.spC (.spT (.lf 25995232 25995232) (.lf 27381890 29443602)) (.spT (.lf 25963760 25963760) (.lf 27355176 29416888)))) (.spT (.spC (.spT (.lf 15209730 16304714) (.lf 20868772 20868772)) (.spT (.lf 15187471 16274163) (.lf 20837619 20837619))) (.spC (.spT (.lf 25932566 25932566) (.lf 27328462 29375268)) (.spT (.lf 25901645 25901645) (.lf 27301800 29348606))))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15160022 16246123) (.lf 20806714 20806714)) (.spT (.lf 15137826 16215658) (.lf 20776054 20776054))) (.spC (.spT (.lf 25870995 25870995) (.lf 27282943 29314206)) (.spT (.lf 25840614 25840614) (.lf 27256312 29287576)))) (.spT (.spC (.spT (.lf 15108318 16186708) (.lf 20745638 20745638)) (.spT (.lf 15025267 16155063) (.lf 20715462 20715462))) (.spC (.spT (.lf 25810499 25810499) (.lf 27220237 29246616)) (.spT (.lf 25780648 25780648) (.lf 27193642 29206723))))) (.spC (.spT (.spC (.spT (.lf 14995108 16064862) (.lf 20685525 20685525)) (.spT (.lf 14973175 16034720) (.lf 20655824 20655824))) (.spC (.spT (.lf 25751057 25751057) (.lf 27167125 29181849)) (.spT (.lf 25721725 25721725) (.lf 27140581 29142034)))) (.spT (.spC (.spT (.lf 14951256 16009054) (.lf 20626357 20626357)) (.spT (.lf 14929365 15978971) (.lf 20597121 20597121))) (.spC (.spT (.lf 25692649 25692649) (.lf 27110337 29119553)) (.spT (.lf 25663826 25663826) (.lf 27097113 29093104)))))) (.spC (.spC (.spT (.spC (.spT (.lf 14900063 15950272) (.lf 20568114 20568114)) (.spT (.lf 14878237 15920277) (.lf 20539335 20539335))) (.spC (.spT (.lf 25635254 25635254) (.lf 27074092 29055893)) (.spT (.lf 25606931 25606931) (.lf 27047679 29029480)))) (.spT (.spC (.spT (.lf 14856468 15894780) (.lf 20510781 20510781)) (.spT (.lf 14827423 15866131) (.lf 20482449 20482449))) (.spC (.spT (.lf 25578854 25578854) (.lf 27021265 28993886)) (.spT (.lf 25551021 25551021) (.lf 26994903 28967523))))) (.spC (.spT (.spC (.spT (.spC (.lf 14813042 15844561) (.lf 14791343 15844561)) (.lf 20454339 20454339)) (.spT (.spC (.lf 14798562 15821853) (.lf 14769658 15814628)) (.lf 20426447 20426447))) (.spC (.spT (.lf 25523430 25523430) (.lf 26975895 28930609)) (.spT (.lf 25496078 25496078) (.lf 26949526 28904240)))) (.spT (.spC (.spT (.spC (.spT (.lf 14068109 14068109) (.lf 14753314 15804071)) (.spT (.lf 14053968 14053968) (.lf 14738892 15782438))) (.lf 20398772 20398772)) (.spT (.spC (.spT (.lf 14039875 14039875) (.lf 14731745 15773148)) (.spT (.lf 14025828 14025828) (.lf 14710133 15751536))) (.lf 20371311 20371311))) (.spC (.spT (.lf 25468963 25468963) (.lf 26923259 28868887)) (.spT (.lf 25442083 25442083) (.lf 26896942 28842569))))))) = true) :=
  ⟨c4_B1b_sub_98, c4_B1b_sub_99⟩
