-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B10_P02_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:22:00.220775+00:00
-- url     : https://prove2.me/submissions/103ed137-7cfd-41e4-8a40-c4ea268a1fb2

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
import Definitions.hex_9e.hex_51.Def_YuHalf_Cert_Data_C4_B10_Base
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

private theorem c4_B10_sub_60_p0 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13059433 19355289) (.lf 15161972 22464678)) (.spT (.lf 13040368 19308182) (.lf 15139838 22413031))) (.lf 19341217 28667290)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_60_p1 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13021285 19268619) (.lf 15117682 22368925)) (.spT (.lf 12979089 19197919) (.lf 15102940 22324700))) (.lf 19322329 28572850)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_60_p2 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12960099 19155220) (.lf 15080842 22277426)) (.spT (.lf 12947455 19114127) (.lf 15066129 22233287))) (.lf 19284645 28469252)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_60_p3 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12928526 19073574) (.lf 15044103 22188174)) (.spT (.lf 12909597 19026739) (.lf 15022076 22136779))) (.lf 19247053 28375272)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_60_p4 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12896940 18986408) (.lf 15007348 22093398)) (.spT (.lf 12871751 18948509) (.lf 14978037 22049431))) (.lf 19209406 28290378)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_60_p5 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12865490 18909349) (.lf 14970752 22008762)) (.spT (.lf 12852914 18868476) (.lf 14956118 21964860))) (.lf 19181295 28196673)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_60_p6 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12840368 18833834) (.lf 14941520 21927195)) (.spT (.lf 12769509 18793041) (.lf 14926914 21883379))) (.lf 19143840 28103024)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_60_p7 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12809035 18756994) (.lf 14905059 21842807)) (.spT (.lf 12796502 18716261) (.lf 14890475 21799055))) (.lf 19115811 28009593)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_60_p8 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12777986 18675330) (.lf 14868929 21753663)) (.spT (.lf 12765471 18591193) (.lf 14854366 21724536))) (.lf 19088152 27926089)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_60_p9 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12743032 18597384) (.lf 14828255 21667297)) (.spT (.lf 12672793 18506507) (.lf 14813859 21631306))) (.lf 19060204 27842246)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_60_p10 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12718216 18471948) (.lf 14799378 21593692)) (.spT (.lf 12705868 18431874) (.lf 14785010 21550587))) (.lf 19023086 27749432)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_60_p11 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12693472 18395437) (.lf 14770585 21511107)) (.spT (.lf 12668800 18358429) (.lf 14741877 21468044))) (.lf 19004527 27675196)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_60_p12 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12656356 18323814) (.lf 14727396 21430374)) (.spT (.lf 12644044 18283857) (.lf 14713070 21387396))) (.lf 18967391 27582418)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_60_p13 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12516854 18250548) (.lf 14698691 21351053)) (.spT (.lf 12498582 18212158) (.lf 14677233 21308137))) (.lf 18939633 27508399)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_60_p14 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12498552 18172853) (.lf 14677198 21268825)) (.spT (.lf 12474212 18143154) (.lf 14648616 21233097))) (.lf 18921147 27434452)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_60_p15 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12468100 18108414) (.lf 14641439 21196842)) (.spT (.lf 12449872 18070118) (.lf 14620033 21154031))) (.lf 18893444 27360578)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_60 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13059433 19355289) (.lf 15161972 22464678)) (.spT (.lf 13040368 19308182) (.lf 15139838 22413031))) (.lf 19341217 28667290)) (.spT (.spC (.spT (.lf 13021285 19268619) (.lf 15117682 22368925)) (.spT (.lf 12979089 19197919) (.lf 15102940 22324700))) (.lf 19322329 28572850))) (.spC (.spT (.spC (.spT (.lf 12960099 19155220) (.lf 15080842 22277426)) (.spT (.lf 12947455 19114127) (.lf 15066129 22233287))) (.lf 19284645 28469252)) (.spT (.spC (.spT (.lf 12928526 19073574) (.lf 15044103 22188174)) (.spT (.lf 12909597 19026739) (.lf 15022076 22136779))) (.lf 19247053 28375272)))) (.spC (.spC (.spT (.spC (.spT (.lf 12896940 18986408) (.lf 15007348 22093398)) (.spT (.lf 12871751 18948509) (.lf 14978037 22049431))) (.lf 19209406 28290378)) (.spT (.spC (.spT (.lf 12865490 18909349) (.lf 14970752 22008762)) (.spT (.lf 12852914 18868476) (.lf 14956118 21964860))) (.lf 19181295 28196673))) (.spC (.spT (.spC (.spT (.lf 12840368 18833834) (.lf 14941520 21927195)) (.spT (.lf 12769509 18793041) (.lf 14926914 21883379))) (.lf 19143840 28103024)) (.spT (.spC (.spT (.lf 12809035 18756994) (.lf 14905059 21842807)) (.spT (.lf 12796502 18716261) (.lf 14890475 21799055))) (.lf 19115811 28009593))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12777986 18675330) (.lf 14868929 21753663)) (.spT (.lf 12765471 18591193) (.lf 14854366 21724536))) (.lf 19088152 27926089)) (.spT (.spC (.spT (.lf 12743032 18597384) (.lf 14828255 21667297)) (.spT (.lf 12672793 18506507) (.lf 14813859 21631306))) (.lf 19060204 27842246))) (.spC (.spT (.spC (.spT (.lf 12718216 18471948) (.lf 14799378 21593692)) (.spT (.lf 12705868 18431874) (.lf 14785010 21550587))) (.lf 19023086 27749432)) (.spT (.spC (.spT (.lf 12693472 18395437) (.lf 14770585 21511107)) (.spT (.lf 12668800 18358429) (.lf 14741877 21468044))) (.lf 19004527 27675196)))) (.spC (.spC (.spT (.spC (.spT (.lf 12656356 18323814) (.lf 14727396 21430374)) (.spT (.lf 12644044 18283857) (.lf 14713070 21387396))) (.lf 18967391 27582418)) (.spT (.spC (.spT (.lf 12516854 18250548) (.lf 14698691 21351053)) (.spT (.lf 12498582 18212158) (.lf 14677233 21308137))) (.lf 18939633 27508399))) (.spC (.spT (.spC (.spT (.lf 12498552 18172853) (.lf 14677198 21268825)) (.spT (.lf 12474212 18143154) (.lf 14648616 21233097))) (.lf 18921147 27434452)) (.spT (.spC (.spT (.lf 12468100 18108414) (.lf 14641439 21196842)) (.spT (.lf 12449872 18070118) (.lf 14620033 21154031))) (.lf 18893444 27360578)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) c4_B10_sub_60_p0 c4_B10_sub_60_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) c4_B10_sub_60_p2 c4_B10_sub_60_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) c4_B10_sub_60_p4 c4_B10_sub_60_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) c4_B10_sub_60_p6 c4_B10_sub_60_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) c4_B10_sub_60_p8 c4_B10_sub_60_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) c4_B10_sub_60_p10 c4_B10_sub_60_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) c4_B10_sub_60_p12 c4_B10_sub_60_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) c4_B10_sub_60_p14 c4_B10_sub_60_p15))))

private theorem c4_B10_sub_61_p0 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12439106 18036959) (.lf 14607391 21118205)) (.spT (.lf 12426970 18004337) (.lf 14593139 21082578))) (.lf 18867897 27266481)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_61_p1 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12403399 17966653) (.lf 14565459 21039054)) (.spT (.lf 12403399 17938480) (.lf 14565459 21010881))) (.lf 18840286 27192850)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_61_p2 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12391295 17902160) (.lf 14551245 20971563)) (.spT (.lf 12379311 17862910) (.lf 14537173 20929345))) (.lf 18821901 27119354)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_61_p3 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12395482 17809147) (.lf 14522853 20900926)) (.spT (.lf 12355156 17770001) (.lf 14508807 20858790))) (.lf 18785175 27036721)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_61_p4 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12343067 17737993) (.lf 14494611 20823760)) (.spT (.lf 12331118 17684635) (.lf 14480579 20795697))) (.lf 18766794 26981614)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_61_p5 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12319088 17674614) (.lf 14466452 20754386)) (.spT (.lf 12307151 17614326) (.lf 14452434 20719341))) (.lf 18748485 26899224)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_61_p6 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12289135 17582748) (.lf 14431277 20683218)) (.spT (.lf 12277215 17550762) (.lf 14417280 20648224))) (.lf 18721039 26826059)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_61_p7 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12265231 17516834) (.lf 14403207 20611273)) (.spT (.lf 12265231 17502851) (.lf 14403207 20597290))) (.lf 18702766 26762102)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_61_p8 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12247579 17458342) (.lf 14382478 20548327)) (.spT (.lf 12235688 17433414) (.lf 14368514 20520400))) (.lf 18675848 26690303)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_61_p9 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12223745 17397433) (.lf 14354489 20481405)) (.spT (.lf 12211866 17372530) (.lf 14340539 20453505))) (.lf 18657619 26617386)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_61_p10 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12143994 17331808) (.lf 14326556 20409779)) (.spT (.lf 12132181 17306929) (.lf 14312619 20381906))) (.lf 18639426 26553713)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_61_p11 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12120339 17280123) (.lf 14298649 20352098)) (.spT (.lf 12108537 17255268) (.lf 14284726 20324252))) (.lf 18621232 26490035)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_61_p12 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12102559 17217753) (.lf 14277673 20285222)) (.spT (.lf 12096663 17163557) (.lf 14270718 20257404))) (.lf 18602971 26417140)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_61_p13 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12078961 17155297) (.lf 14249834 20216785)) (.spT (.lf 12078961 17127519) (.lf 14249834 20189007))) (.lf 18575748 26353618)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_61_p14 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12067171 17100806) (.lf 14235925 20159306)) (.spT (.lf 12043648 17051267) (.lf 14208175 20131555))) (.lf 18557616 26290149)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_61_p15 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12043642 17014674) (.lf 14208168 20094961)) (.spT (.lf 12031893 16983025) (.lf 14194306 20060306))) (.lf 22884698 32310025)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_61 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12439106 18036959) (.lf 14607391 21118205)) (.spT (.lf 12426970 18004337) (.lf 14593139 21082578))) (.lf 18867897 27266481)) (.spT (.spC (.spT (.lf 12403399 17966653) (.lf 14565459 21039054)) (.spT (.lf 12403399 17938480) (.lf 14565459 21010881))) (.lf 18840286 27192850))) (.spC (.spT (.spC (.spT (.lf 12391295 17902160) (.lf 14551245 20971563)) (.spT (.lf 12379311 17862910) (.lf 14537173 20929345))) (.lf 18821901 27119354)) (.spT (.spC (.spT (.lf 12395482 17809147) (.lf 14522853 20900926)) (.spT (.lf 12355156 17770001) (.lf 14508807 20858790))) (.lf 18785175 27036721)))) (.spC (.spC (.spT (.spC (.spT (.lf 12343067 17737993) (.lf 14494611 20823760)) (.spT (.lf 12331118 17684635) (.lf 14480579 20795697))) (.lf 18766794 26981614)) (.spT (.spC (.spT (.lf 12319088 17674614) (.lf 14466452 20754386)) (.spT (.lf 12307151 17614326) (.lf 14452434 20719341))) (.lf 18748485 26899224))) (.spC (.spT (.spC (.spT (.lf 12289135 17582748) (.lf 14431277 20683218)) (.spT (.lf 12277215 17550762) (.lf 14417280 20648224))) (.lf 18721039 26826059)) (.spT (.spC (.spT (.lf 12265231 17516834) (.lf 14403207 20611273)) (.spT (.lf 12265231 17502851) (.lf 14403207 20597290))) (.lf 18702766 26762102))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12247579 17458342) (.lf 14382478 20548327)) (.spT (.lf 12235688 17433414) (.lf 14368514 20520400))) (.lf 18675848 26690303)) (.spT (.spC (.spT (.lf 12223745 17397433) (.lf 14354489 20481405)) (.spT (.lf 12211866 17372530) (.lf 14340539 20453505))) (.lf 18657619 26617386))) (.spC (.spT (.spC (.spT (.lf 12143994 17331808) (.lf 14326556 20409779)) (.spT (.lf 12132181 17306929) (.lf 14312619 20381906))) (.lf 18639426 26553713)) (.spT (.spC (.spT (.lf 12120339 17280123) (.lf 14298649 20352098)) (.spT (.lf 12108537 17255268) (.lf 14284726 20324252))) (.lf 18621232 26490035)))) (.spC (.spC (.spT (.spC (.spT (.lf 12102559 17217753) (.lf 14277673 20285222)) (.spT (.lf 12096663 17163557) (.lf 14270718 20257404))) (.lf 18602971 26417140)) (.spT (.spC (.spT (.lf 12078961 17155297) (.lf 14249834 20216785)) (.spT (.lf 12078961 17127519) (.lf 14249834 20189007))) (.lf 18575748 26353618))) (.spC (.spT (.spC (.spT (.lf 12067171 17100806) (.lf 14235925 20159306)) (.spT (.lf 12043648 17051267) (.lf 14208175 20131555))) (.lf 18557616 26290149)) (.spT (.spC (.spT (.lf 12043642 17014674) (.lf 14208168 20094961)) (.spT (.lf 12031893 16983025) (.lf 14194306 20060306))) (.lf 22884698 32310025)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) c4_B10_sub_61_p0 c4_B10_sub_61_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) c4_B10_sub_61_p2 c4_B10_sub_61_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) c4_B10_sub_61_p4 c4_B10_sub_61_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) c4_B10_sub_61_p6 c4_B10_sub_61_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) c4_B10_sub_61_p8 c4_B10_sub_61_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) c4_B10_sub_61_p10 c4_B10_sub_61_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) c4_B10_sub_61_p12 c4_B10_sub_61_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) c4_B10_sub_61_p14 c4_B10_sub_61_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13059433 19355289) (.lf 15161972 22464678)) (.spT (.lf 13040368 19308182) (.lf 15139838 22413031))) (.lf 19341217 28667290)) (.spT (.spC (.spT (.lf 13021285 19268619) (.lf 15117682 22368925)) (.spT (.lf 12979089 19197919) (.lf 15102940 22324700))) (.lf 19322329 28572850))) (.spC (.spT (.spC (.spT (.lf 12960099 19155220) (.lf 15080842 22277426)) (.spT (.lf 12947455 19114127) (.lf 15066129 22233287))) (.lf 19284645 28469252)) (.spT (.spC (.spT (.lf 12928526 19073574) (.lf 15044103 22188174)) (.spT (.lf 12909597 19026739) (.lf 15022076 22136779))) (.lf 19247053 28375272)))) (.spC (.spC (.spT (.spC (.spT (.lf 12896940 18986408) (.lf 15007348 22093398)) (.spT (.lf 12871751 18948509) (.lf 14978037 22049431))) (.lf 19209406 28290378)) (.spT (.spC (.spT (.lf 12865490 18909349) (.lf 14970752 22008762)) (.spT (.lf 12852914 18868476) (.lf 14956118 21964860))) (.lf 19181295 28196673))) (.spC (.spT (.spC (.spT (.lf 12840368 18833834) (.lf 14941520 21927195)) (.spT (.lf 12769509 18793041) (.lf 14926914 21883379))) (.lf 19143840 28103024)) (.spT (.spC (.spT (.lf 12809035 18756994) (.lf 14905059 21842807)) (.spT (.lf 12796502 18716261) (.lf 14890475 21799055))) (.lf 19115811 28009593))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12777986 18675330) (.lf 14868929 21753663)) (.spT (.lf 12765471 18591193) (.lf 14854366 21724536))) (.lf 19088152 27926089)) (.spT (.spC (.spT (.lf 12743032 18597384) (.lf 14828255 21667297)) (.spT (.lf 12672793 18506507) (.lf 14813859 21631306))) (.lf 19060204 27842246))) (.spC (.spT (.spC (.spT (.lf 12718216 18471948) (.lf 14799378 21593692)) (.spT (.lf 12705868 18431874) (.lf 14785010 21550587))) (.lf 19023086 27749432)) (.spT (.spC (.spT (.lf 12693472 18395437) (.lf 14770585 21511107)) (.spT (.lf 12668800 18358429) (.lf 14741877 21468044))) (.lf 19004527 27675196)))) (.spC (.spC (.spT (.spC (.spT (.lf 12656356 18323814) (.lf 14727396 21430374)) (.spT (.lf 12644044 18283857) (.lf 14713070 21387396))) (.lf 18967391 27582418)) (.spT (.spC (.spT (.lf 12516854 18250548) (.lf 14698691 21351053)) (.spT (.lf 12498582 18212158) (.lf 14677233 21308137))) (.lf 18939633 27508399))) (.spC (.spT (.spC (.spT (.lf 12498552 18172853) (.lf 14677198 21268825)) (.spT (.lf 12474212 18143154) (.lf 14648616 21233097))) (.lf 18921147 27434452)) (.spT (.spC (.spT (.lf 12468100 18108414) (.lf 14641439 21196842)) (.spT (.lf 12449872 18070118) (.lf 14620033 21154031))) (.lf 18893444 27360578)))))) = true) ∧
    (evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12439106 18036959) (.lf 14607391 21118205)) (.spT (.lf 12426970 18004337) (.lf 14593139 21082578))) (.lf 18867897 27266481)) (.spT (.spC (.spT (.lf 12403399 17966653) (.lf 14565459 21039054)) (.spT (.lf 12403399 17938480) (.lf 14565459 21010881))) (.lf 18840286 27192850))) (.spC (.spT (.spC (.spT (.lf 12391295 17902160) (.lf 14551245 20971563)) (.spT (.lf 12379311 17862910) (.lf 14537173 20929345))) (.lf 18821901 27119354)) (.spT (.spC (.spT (.lf 12395482 17809147) (.lf 14522853 20900926)) (.spT (.lf 12355156 17770001) (.lf 14508807 20858790))) (.lf 18785175 27036721)))) (.spC (.spC (.spT (.spC (.spT (.lf 12343067 17737993) (.lf 14494611 20823760)) (.spT (.lf 12331118 17684635) (.lf 14480579 20795697))) (.lf 18766794 26981614)) (.spT (.spC (.spT (.lf 12319088 17674614) (.lf 14466452 20754386)) (.spT (.lf 12307151 17614326) (.lf 14452434 20719341))) (.lf 18748485 26899224))) (.spC (.spT (.spC (.spT (.lf 12289135 17582748) (.lf 14431277 20683218)) (.spT (.lf 12277215 17550762) (.lf 14417280 20648224))) (.lf 18721039 26826059)) (.spT (.spC (.spT (.lf 12265231 17516834) (.lf 14403207 20611273)) (.spT (.lf 12265231 17502851) (.lf 14403207 20597290))) (.lf 18702766 26762102))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12247579 17458342) (.lf 14382478 20548327)) (.spT (.lf 12235688 17433414) (.lf 14368514 20520400))) (.lf 18675848 26690303)) (.spT (.spC (.spT (.lf 12223745 17397433) (.lf 14354489 20481405)) (.spT (.lf 12211866 17372530) (.lf 14340539 20453505))) (.lf 18657619 26617386))) (.spC (.spT (.spC (.spT (.lf 12143994 17331808) (.lf 14326556 20409779)) (.spT (.lf 12132181 17306929) (.lf 14312619 20381906))) (.lf 18639426 26553713)) (.spT (.spC (.spT (.lf 12120339 17280123) (.lf 14298649 20352098)) (.spT (.lf 12108537 17255268) (.lf 14284726 20324252))) (.lf 18621232 26490035)))) (.spC (.spC (.spT (.spC (.spT (.lf 12102559 17217753) (.lf 14277673 20285222)) (.spT (.lf 12096663 17163557) (.lf 14270718 20257404))) (.lf 18602971 26417140)) (.spT (.spC (.spT (.lf 12078961 17155297) (.lf 14249834 20216785)) (.spT (.lf 12078961 17127519) (.lf 14249834 20189007))) (.lf 18575748 26353618))) (.spC (.spT (.spC (.spT (.lf 12067171 17100806) (.lf 14235925 20159306)) (.spT (.lf 12043648 17051267) (.lf 14208175 20131555))) (.lf 18557616 26290149)) (.spT (.spC (.spT (.lf 12043642 17014674) (.lf 14208168 20094961)) (.spT (.lf 12031893 16983025) (.lf 14194306 20060306))) (.lf 22884698 32310025)))))) = true) :=
  ⟨c4_B10_sub_60, c4_B10_sub_61⟩
