-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P02_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:20:43.098853+00:00
-- url     : https://prove2.me/submissions/002b9c3a-90a9-4431-b0fe-5e849a7eb33e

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_50_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9105425 9105425) (.lf 11534092 11534092)) (.spT (.lf 9092441 9092441) (.lf 11521890 11521890))) (.spC (.spT (.lf 13962759 13962759) (.lf 15067764 15284269)) (.spT (.lf 13951340 13951340) (.lf 15060403 15276908)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_50_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9079508 9079508) (.lf 11509739 11509739)) (.spT (.lf 9066627 9066627) (.lf 11497639 11497639))) (.spC (.spT (.lf 13939970 13939970) (.lf 15045681 15264735)) (.spT (.lf 13928651 13928651) (.lf 15038334 15250042)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_50_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20029689 20029689) (.lf 22283354 22638912)) (.spT (.lf 20010858 20010858) (.lf 22261571 22617130))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_50_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9053796 9053796) (.lf 11485588 11485588)) (.spT (.lf 9041015 9041015) (.lf 11473587 11473587))) (.spC (.spT (.lf 13917380 13917380) (.lf 15027143 15238423)) (.spT (.lf 13906158 13906158) (.lf 15012475 15231089)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_50_p4 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9028284 9028284) (.lf 11461635 11461635)) (.spT (.lf 9015603 9015603) (.lf 11449732 11449732))) (.spC (.spT (.lf 13894985 13894985) (.lf 15005162 15217569)) (.spT (.lf 13883861 13883861) (.lf 14997839 15210245)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_50_p5 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19992218 19992218) (.lf 22250760 22603722)) (.spT (.lf 19973766 19973766) (.lf 22229030 22581993))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_50_p6 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9002972 9002972) (.lf 11437878 11437878)) (.spT (.lf 8990389 8990389) (.lf 11426072 11426072))) (.spC (.spT (.lf 13872784 13872784) (.lf 14983250 15196228)) (.spT (.lf 13861755 13861755) (.lf 14975941 15188919)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_50_p7 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8977856 8977856) (.lf 11414315 11414315)) (.spT (.lf 8965371 8965371) (.lf 11402606 11402606))) (.spC (.spT (.lf 13850774 13850774) (.lf 14961280 15174176)) (.spT (.lf 13839840 13839840) (.lf 14953986 15166882)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_50_p8 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19955501 19955501) (.lf 22218272 22562545)) (.spT (.lf 19937419 19937419) (.lf 22196585 22551702))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_50_p9 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8952935 8952935) (.lf 11390944 11390944)) (.spT (.lf 8940546 8940546) (.lf 11379329 11379329))) (.spC (.spT (.lf 13828953 13828953) (.lf 14939393 15152432)) (.spT (.lf 13818113 13818113) (.lf 14932109 15145148)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_50_p10 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8928205 8928205) (.lf 11367762 11367762)) (.spT (.lf 8915912 8915912) (.lf 11356242 11356242))) (.spC (.spT (.lf 13807319 13807319) (.lf 14922604 15136711)) (.spT (.lf 13796571 13796571) (.lf 14908017 15122124)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_50_p11 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19919518 19919518) (.lf 24796311 24796311)) (.spT (.lf 19901798 19901798) (.lf 22177610 22521731))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_50 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9105425 9105425) (.lf 11534092 11534092)) (.spT (.lf 9092441 9092441) (.lf 11521890 11521890))) (.spC (.spT (.lf 13962759 13962759) (.lf 15067764 15284269)) (.spT (.lf 13951340 13951340) (.lf 15060403 15276908)))) (.spT (.spC (.spT (.lf 9079508 9079508) (.lf 11509739 11509739)) (.spT (.lf 9066627 9066627) (.lf 11497639 11497639))) (.spC (.spT (.lf 13939970 13939970) (.lf 15045681 15264735)) (.spT (.lf 13928651 13928651) (.lf 15038334 15250042))))) (.spC (.spT (.lf 20029689 20029689) (.lf 22283354 22638912)) (.spT (.lf 20010858 20010858) (.lf 22261571 22617130)))) (.spT (.spC (.spT (.spC (.spT (.lf 9053796 9053796) (.lf 11485588 11485588)) (.spT (.lf 9041015 9041015) (.lf 11473587 11473587))) (.spC (.spT (.lf 13917380 13917380) (.lf 15027143 15238423)) (.spT (.lf 13906158 13906158) (.lf 15012475 15231089)))) (.spT (.spC (.spT (.lf 9028284 9028284) (.lf 11461635 11461635)) (.spT (.lf 9015603 9015603) (.lf 11449732 11449732))) (.spC (.spT (.lf 13894985 13894985) (.lf 15005162 15217569)) (.spT (.lf 13883861 13883861) (.lf 14997839 15210245))))) (.spC (.spT (.lf 19992218 19992218) (.lf 22250760 22603722)) (.spT (.lf 19973766 19973766) (.lf 22229030 22581993))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9002972 9002972) (.lf 11437878 11437878)) (.spT (.lf 8990389 8990389) (.lf 11426072 11426072))) (.spC (.spT (.lf 13872784 13872784) (.lf 14983250 15196228)) (.spT (.lf 13861755 13861755) (.lf 14975941 15188919)))) (.spT (.spC (.spT (.lf 8977856 8977856) (.lf 11414315 11414315)) (.spT (.lf 8965371 8965371) (.lf 11402606 11402606))) (.spC (.spT (.lf 13850774 13850774) (.lf 14961280 15174176)) (.spT (.lf 13839840 13839840) (.lf 14953986 15166882))))) (.spC (.spT (.lf 19955501 19955501) (.lf 22218272 22562545)) (.spT (.lf 19937419 19937419) (.lf 22196585 22551702)))) (.spT (.spC (.spT (.spC (.spT (.lf 8952935 8952935) (.lf 11390944 11390944)) (.spT (.lf 8940546 8940546) (.lf 11379329 11379329))) (.spC (.spT (.lf 13828953 13828953) (.lf 14939393 15152432)) (.spT (.lf 13818113 13818113) (.lf 14932109 15145148)))) (.spT (.spC (.spT (.lf 8928205 8928205) (.lf 11367762 11367762)) (.spT (.lf 8915912 8915912) (.lf 11356242 11356242))) (.spC (.spT (.lf 13807319 13807319) (.lf 14922604 15136711)) (.spT (.lf 13796571 13796571) (.lf 14908017 15122124))))) (.spC (.spT (.lf 19919518 19919518) (.lf 24796311 24796311)) (.spT (.lf 19901798 19901798) (.lf 22177610 22521731)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩) (by decide +kernel) c4_B0b_sub_50_p0 c4_B0b_sub_50_p1) c4_B0b_sub_50_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩) (by decide +kernel) c4_B0b_sub_50_p3 c4_B0b_sub_50_p4) c4_B0b_sub_50_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩) (by decide +kernel) c4_B0b_sub_50_p6 c4_B0b_sub_50_p7) c4_B0b_sub_50_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩) (by decide +kernel) c4_B0b_sub_50_p9 c4_B0b_sub_50_p10) c4_B0b_sub_50_p11)))

private theorem c4_B0b_sub_51_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36047574 36047574) (.lf 40029481 40935684)) (.spT (.lf 35901506 35901506) (.lf 39892928 40799132))) (.spC (.spT (.lf 35760689 35760689) (.lf 39756869 40663072)) (.spT (.lf 35624885 35624885) (.lf 39640564 40527383)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_51_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35493867 35493867) (.lf 39505324 40392200)) (.spT (.lf 35367423 35367423) (.lf 39408970 40276574))) (.spC (.spT (.lf 35245354 35245354) (.lf 39274524 40161287)) (.spT (.lf 35127470 35127470) (.lf 39197891 40046337)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_51_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35013594 35013594) (.lf 39065253 39932882)) (.spT (.lf 34903557 34903557) (.lf 38989028 39818545))) (.spC (.spT (.lf 34797200 34797200) (.lf 38874877 39742395)) (.spT (.lf 34694373 34694373) (.lf 38799023 39628614)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_51_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34594933 34594933) (.lf 38685979 39534404)) (.spT (.lf 34498746 34498746) (.lf 38629365 39458920))) (.spC (.spT (.lf 34405683 34405683) (.lf 38535156 39364748)) (.spT (.lf 34315622 34315622) (.lf 38459966 39270759)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_51_p4 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34228449 34228449) (.lf 38387576 39199447)) (.spT (.lf 34144054 34144054) (.lf 38312673 39124544))) (.spC (.spT (.lf 34062333 34062333) (.lf 38237917 39049788)) (.spT (.lf 33983186 33983186) (.lf 38163306 38975177)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_51_p5 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33906520 33906520) (.lf 38088922 38900766)) (.spT (.lf 33832244 33832244) (.lf 38033155 38826409))) (.spC (.spT (.lf 33760273 33760273) (.lf 37977515 38770769)) (.spT (.lf 33690525 33690525) (.lf 42911160 42911160)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_51_p6 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33622922 33622922) (.lf 42858155 42858155)) (.spT (.lf 33557391 33557391) (.lf 42807148 42807148))) (.spC (.spT (.lf 33493859 33493859) (.lf 42758069 42758069)) (.spT (.lf 33432259 33432259) (.lf 42710851 42710851)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_51_p7 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33372527 33372527) (.lf 42665430 42665430)) (.spT (.lf 33314599 33314599) (.lf 42621746 42621746))) (.spC (.spT (.lf 33258418 33258418) (.lf 42579740 42579740)) (.spT (.lf 33203925 33203925) (.lf 42539355 42539355)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_51 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36047574 36047574) (.lf 40029481 40935684)) (.spT (.lf 35901506 35901506) (.lf 39892928 40799132))) (.spC (.spT (.lf 35760689 35760689) (.lf 39756869 40663072)) (.spT (.lf 35624885 35624885) (.lf 39640564 40527383)))) (.spC (.spC (.spT (.lf 35493867 35493867) (.lf 39505324 40392200)) (.spT (.lf 35367423 35367423) (.lf 39408970 40276574))) (.spC (.spT (.lf 35245354 35245354) (.lf 39274524 40161287)) (.spT (.lf 35127470 35127470) (.lf 39197891 40046337))))) (.spC (.spC (.spC (.spT (.lf 35013594 35013594) (.lf 39065253 39932882)) (.spT (.lf 34903557 34903557) (.lf 38989028 39818545))) (.spC (.spT (.lf 34797200 34797200) (.lf 38874877 39742395)) (.spT (.lf 34694373 34694373) (.lf 38799023 39628614)))) (.spC (.spC (.spT (.lf 34594933 34594933) (.lf 38685979 39534404)) (.spT (.lf 34498746 34498746) (.lf 38629365 39458920))) (.spC (.spT (.lf 34405683 34405683) (.lf 38535156 39364748)) (.spT (.lf 34315622 34315622) (.lf 38459966 39270759)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34228449 34228449) (.lf 38387576 39199447)) (.spT (.lf 34144054 34144054) (.lf 38312673 39124544))) (.spC (.spT (.lf 34062333 34062333) (.lf 38237917 39049788)) (.spT (.lf 33983186 33983186) (.lf 38163306 38975177)))) (.spC (.spC (.spT (.lf 33906520 33906520) (.lf 38088922 38900766)) (.spT (.lf 33832244 33832244) (.lf 38033155 38826409))) (.spC (.spT (.lf 33760273 33760273) (.lf 37977515 38770769)) (.spT (.lf 33690525 33690525) (.lf 42911160 42911160))))) (.spC (.spC (.spC (.spT (.lf 33622922 33622922) (.lf 42858155 42858155)) (.spT (.lf 33557391 33557391) (.lf 42807148 42807148))) (.spC (.spT (.lf 33493859 33493859) (.lf 42758069 42758069)) (.spT (.lf 33432259 33432259) (.lf 42710851 42710851)))) (.spC (.spC (.spT (.lf 33372527 33372527) (.lf 42665430 42665430)) (.spT (.lf 33314599 33314599) (.lf 42621746 42621746))) (.spC (.spT (.lf 33258418 33258418) (.lf 42579740 42579740)) (.spT (.lf 33203925 33203925) (.lf 42539355 42539355))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B0b_sub_51_p0 c4_B0b_sub_51_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B0b_sub_51_p2 c4_B0b_sub_51_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B0b_sub_51_p4 c4_B0b_sub_51_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) c4_B0b_sub_51_p6 c4_B0b_sub_51_p7)))

private theorem c4_B0b_sub_52_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33151067 33151067) (.lf 42500540 42500540)) (.spT (.lf 33099792 33099792) (.lf 42463241 42463241))) (.spC (.spT (.lf 33050048 33050048) (.lf 42427412 42427412)) (.spT (.lf 33001789 33001789) (.lf 42393003 42393003)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_52_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32954968 32954968) (.lf 42359971 42359971)) (.spT (.lf 32909542 32909542) (.lf 42328272 42328272))) (.spC (.spT (.lf 32865467 32865467) (.lf 42297864 42297864)) (.spT (.lf 32822703 32822703) (.lf 42268707 42268707)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_52_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32781211 32781211) (.lf 42240764 42240764)) (.spT (.lf 32740953 32740953) (.lf 42213997 42213997))) (.spC (.spT (.lf 32701893 32701893) (.lf 42188370 42188370)) (.spT (.lf 32663996 32663996) (.lf 42163851 42163851)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_52_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32627228 32627228) (.lf 42140406 42140406)) (.spT (.lf 32591558 32591558) (.lf 42118003 42118003))) (.spC (.spT (.lf 32556954 32556954) (.lf 42096612 42096612)) (.spT (.lf 32523386 32523386) (.lf 42076204 42076204)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_52_p4 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32490825 32490825) (.lf 42056751 42056751)) (.spT (.lf 32459244 32459244) (.lf 42038226 42038226))) (.spC (.spT (.lf 32428616 32428616) (.lf 42020602 42020602)) (.spT (.lf 32398914 32398914) (.lf 42003855 42003855)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_52_p5 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32370114 32370114) (.lf 41987959 41987959)) (.spT (.lf 32342192 32342192) (.lf 41972892 41972892))) (.spC (.spT (.lf 32315124 32315124) (.lf 41958631 41958631)) (.spT (.lf 32288888 32288888) (.lf 41945154 41945154)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_52_p6 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32263462 32263462) (.lf 41932439 41932439)) (.spT (.lf 32238826 32238826) (.lf 41920467 41920467))) (.spC (.spT (.lf 31909194 32468956) (.lf 41909218 41909218)) (.spT (.lf 31893621 32453453) (.lf 41898673 41898673)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_52_p7 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 31878040 32437933) (.lf 31878040 32437933)) (.lf 41888812 41888812)) (.spT (.spC (.lf 31862475 32422438) (.lf 31862475 32422438)) (.lf 41879620 41879620))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_52_p8 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 31790874 32404537) (.lf 31790874 32404537)) (.lf 41871077 41871077)) (.spT (.spC (.lf 31775358 32389057) (.lf 31775358 32389057)) (.lf 41863168 41863168))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_52 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 33151067 33151067) (.lf 42500540 42500540)) (.spT (.lf 33099792 33099792) (.lf 42463241 42463241))) (.spC (.spT (.lf 33050048 33050048) (.lf 42427412 42427412)) (.spT (.lf 33001789 33001789) (.lf 42393003 42393003)))) (.spC (.spC (.spT (.lf 32954968 32954968) (.lf 42359971 42359971)) (.spT (.lf 32909542 32909542) (.lf 42328272 42328272))) (.spC (.spT (.lf 32865467 32865467) (.lf 42297864 42297864)) (.spT (.lf 32822703 32822703) (.lf 42268707 42268707))))) (.spC (.spC (.spC (.spT (.lf 32781211 32781211) (.lf 42240764 42240764)) (.spT (.lf 32740953 32740953) (.lf 42213997 42213997))) (.spC (.spT (.lf 32701893 32701893) (.lf 42188370 42188370)) (.spT (.lf 32663996 32663996) (.lf 42163851 42163851)))) (.spC (.spC (.spT (.lf 32627228 32627228) (.lf 42140406 42140406)) (.spT (.lf 32591558 32591558) (.lf 42118003 42118003))) (.spC (.spT (.lf 32556954 32556954) (.lf 42096612 42096612)) (.spT (.lf 32523386 32523386) (.lf 42076204 42076204)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32490825 32490825) (.lf 42056751 42056751)) (.spT (.lf 32459244 32459244) (.lf 42038226 42038226))) (.spC (.spT (.lf 32428616 32428616) (.lf 42020602 42020602)) (.spT (.lf 32398914 32398914) (.lf 42003855 42003855)))) (.spC (.spC (.spT (.lf 32370114 32370114) (.lf 41987959 41987959)) (.spT (.lf 32342192 32342192) (.lf 41972892 41972892))) (.spC (.spT (.lf 32315124 32315124) (.lf 41958631 41958631)) (.spT (.lf 32288888 32288888) (.lf 41945154 41945154))))) (.spC (.spC (.spC (.spT (.lf 32263462 32263462) (.lf 41932439 41932439)) (.spT (.lf 32238826 32238826) (.lf 41920467 41920467))) (.spC (.spT (.lf 31909194 32468956) (.lf 41909218 41909218)) (.spT (.lf 31893621 32453453) (.lf 41898673 41898673)))) (.spC (.spC (.spT (.spC (.lf 31878040 32437933) (.lf 31878040 32437933)) (.lf 41888812 41888812)) (.spT (.spC (.lf 31862475 32422438) (.lf 31862475 32422438)) (.lf 41879620 41879620))) (.spC (.spT (.spC (.lf 31790874 32404537) (.lf 31790874 32404537)) (.lf 41871077 41871077)) (.spT (.spC (.lf 31775358 32389057) (.lf 31775358 32389057)) (.lf 41863168 41863168))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) c4_B0b_sub_52_p0 c4_B0b_sub_52_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) c4_B0b_sub_52_p2 c4_B0b_sub_52_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) c4_B0b_sub_52_p4 c4_B0b_sub_52_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) c4_B0b_sub_52_p6 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) c4_B0b_sub_52_p7 c4_B0b_sub_52_p8))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9105425 9105425) (.lf 11534092 11534092)) (.spT (.lf 9092441 9092441) (.lf 11521890 11521890))) (.spC (.spT (.lf 13962759 13962759) (.lf 15067764 15284269)) (.spT (.lf 13951340 13951340) (.lf 15060403 15276908)))) (.spT (.spC (.spT (.lf 9079508 9079508) (.lf 11509739 11509739)) (.spT (.lf 9066627 9066627) (.lf 11497639 11497639))) (.spC (.spT (.lf 13939970 13939970) (.lf 15045681 15264735)) (.spT (.lf 13928651 13928651) (.lf 15038334 15250042))))) (.spC (.spT (.lf 20029689 20029689) (.lf 22283354 22638912)) (.spT (.lf 20010858 20010858) (.lf 22261571 22617130)))) (.spT (.spC (.spT (.spC (.spT (.lf 9053796 9053796) (.lf 11485588 11485588)) (.spT (.lf 9041015 9041015) (.lf 11473587 11473587))) (.spC (.spT (.lf 13917380 13917380) (.lf 15027143 15238423)) (.spT (.lf 13906158 13906158) (.lf 15012475 15231089)))) (.spT (.spC (.spT (.lf 9028284 9028284) (.lf 11461635 11461635)) (.spT (.lf 9015603 9015603) (.lf 11449732 11449732))) (.spC (.spT (.lf 13894985 13894985) (.lf 15005162 15217569)) (.spT (.lf 13883861 13883861) (.lf 14997839 15210245))))) (.spC (.spT (.lf 19992218 19992218) (.lf 22250760 22603722)) (.spT (.lf 19973766 19973766) (.lf 22229030 22581993))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9002972 9002972) (.lf 11437878 11437878)) (.spT (.lf 8990389 8990389) (.lf 11426072 11426072))) (.spC (.spT (.lf 13872784 13872784) (.lf 14983250 15196228)) (.spT (.lf 13861755 13861755) (.lf 14975941 15188919)))) (.spT (.spC (.spT (.lf 8977856 8977856) (.lf 11414315 11414315)) (.spT (.lf 8965371 8965371) (.lf 11402606 11402606))) (.spC (.spT (.lf 13850774 13850774) (.lf 14961280 15174176)) (.spT (.lf 13839840 13839840) (.lf 14953986 15166882))))) (.spC (.spT (.lf 19955501 19955501) (.lf 22218272 22562545)) (.spT (.lf 19937419 19937419) (.lf 22196585 22551702)))) (.spT (.spC (.spT (.spC (.spT (.lf 8952935 8952935) (.lf 11390944 11390944)) (.spT (.lf 8940546 8940546) (.lf 11379329 11379329))) (.spC (.spT (.lf 13828953 13828953) (.lf 14939393 15152432)) (.spT (.lf 13818113 13818113) (.lf 14932109 15145148)))) (.spT (.spC (.spT (.lf 8928205 8928205) (.lf 11367762 11367762)) (.spT (.lf 8915912 8915912) (.lf 11356242 11356242))) (.spC (.spT (.lf 13807319 13807319) (.lf 14922604 15136711)) (.spT (.lf 13796571 13796571) (.lf 14908017 15122124))))) (.spC (.spT (.lf 19919518 19919518) (.lf 24796311 24796311)) (.spT (.lf 19901798 19901798) (.lf 22177610 22521731)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36047574 36047574) (.lf 40029481 40935684)) (.spT (.lf 35901506 35901506) (.lf 39892928 40799132))) (.spC (.spT (.lf 35760689 35760689) (.lf 39756869 40663072)) (.spT (.lf 35624885 35624885) (.lf 39640564 40527383)))) (.spC (.spC (.spT (.lf 35493867 35493867) (.lf 39505324 40392200)) (.spT (.lf 35367423 35367423) (.lf 39408970 40276574))) (.spC (.spT (.lf 35245354 35245354) (.lf 39274524 40161287)) (.spT (.lf 35127470 35127470) (.lf 39197891 40046337))))) (.spC (.spC (.spC (.spT (.lf 35013594 35013594) (.lf 39065253 39932882)) (.spT (.lf 34903557 34903557) (.lf 38989028 39818545))) (.spC (.spT (.lf 34797200 34797200) (.lf 38874877 39742395)) (.spT (.lf 34694373 34694373) (.lf 38799023 39628614)))) (.spC (.spC (.spT (.lf 34594933 34594933) (.lf 38685979 39534404)) (.spT (.lf 34498746 34498746) (.lf 38629365 39458920))) (.spC (.spT (.lf 34405683 34405683) (.lf 38535156 39364748)) (.spT (.lf 34315622 34315622) (.lf 38459966 39270759)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34228449 34228449) (.lf 38387576 39199447)) (.spT (.lf 34144054 34144054) (.lf 38312673 39124544))) (.spC (.spT (.lf 34062333 34062333) (.lf 38237917 39049788)) (.spT (.lf 33983186 33983186) (.lf 38163306 38975177)))) (.spC (.spC (.spT (.lf 33906520 33906520) (.lf 38088922 38900766)) (.spT (.lf 33832244 33832244) (.lf 38033155 38826409))) (.spC (.spT (.lf 33760273 33760273) (.lf 37977515 38770769)) (.spT (.lf 33690525 33690525) (.lf 42911160 42911160))))) (.spC (.spC (.spC (.spT (.lf 33622922 33622922) (.lf 42858155 42858155)) (.spT (.lf 33557391 33557391) (.lf 42807148 42807148))) (.spC (.spT (.lf 33493859 33493859) (.lf 42758069 42758069)) (.spT (.lf 33432259 33432259) (.lf 42710851 42710851)))) (.spC (.spC (.spT (.lf 33372527 33372527) (.lf 42665430 42665430)) (.spT (.lf 33314599 33314599) (.lf 42621746 42621746))) (.spC (.spT (.lf 33258418 33258418) (.lf 42579740 42579740)) (.spT (.lf 33203925 33203925) (.lf 42539355 42539355))))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 33151067 33151067) (.lf 42500540 42500540)) (.spT (.lf 33099792 33099792) (.lf 42463241 42463241))) (.spC (.spT (.lf 33050048 33050048) (.lf 42427412 42427412)) (.spT (.lf 33001789 33001789) (.lf 42393003 42393003)))) (.spC (.spC (.spT (.lf 32954968 32954968) (.lf 42359971 42359971)) (.spT (.lf 32909542 32909542) (.lf 42328272 42328272))) (.spC (.spT (.lf 32865467 32865467) (.lf 42297864 42297864)) (.spT (.lf 32822703 32822703) (.lf 42268707 42268707))))) (.spC (.spC (.spC (.spT (.lf 32781211 32781211) (.lf 42240764 42240764)) (.spT (.lf 32740953 32740953) (.lf 42213997 42213997))) (.spC (.spT (.lf 32701893 32701893) (.lf 42188370 42188370)) (.spT (.lf 32663996 32663996) (.lf 42163851 42163851)))) (.spC (.spC (.spT (.lf 32627228 32627228) (.lf 42140406 42140406)) (.spT (.lf 32591558 32591558) (.lf 42118003 42118003))) (.spC (.spT (.lf 32556954 32556954) (.lf 42096612 42096612)) (.spT (.lf 32523386 32523386) (.lf 42076204 42076204)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32490825 32490825) (.lf 42056751 42056751)) (.spT (.lf 32459244 32459244) (.lf 42038226 42038226))) (.spC (.spT (.lf 32428616 32428616) (.lf 42020602 42020602)) (.spT (.lf 32398914 32398914) (.lf 42003855 42003855)))) (.spC (.spC (.spT (.lf 32370114 32370114) (.lf 41987959 41987959)) (.spT (.lf 32342192 32342192) (.lf 41972892 41972892))) (.spC (.spT (.lf 32315124 32315124) (.lf 41958631 41958631)) (.spT (.lf 32288888 32288888) (.lf 41945154 41945154))))) (.spC (.spC (.spC (.spT (.lf 32263462 32263462) (.lf 41932439 41932439)) (.spT (.lf 32238826 32238826) (.lf 41920467 41920467))) (.spC (.spT (.lf 31909194 32468956) (.lf 41909218 41909218)) (.spT (.lf 31893621 32453453) (.lf 41898673 41898673)))) (.spC (.spC (.spT (.spC (.lf 31878040 32437933) (.lf 31878040 32437933)) (.lf 41888812 41888812)) (.spT (.spC (.lf 31862475 32422438) (.lf 31862475 32422438)) (.lf 41879620 41879620))) (.spC (.spT (.spC (.lf 31790874 32404537) (.lf 31790874 32404537)) (.lf 41871077 41871077)) (.spT (.spC (.lf 31775358 32389057) (.lf 31775358 32389057)) (.lf 41863168 41863168))))))) = true) :=
  ⟨c4_B0b_sub_50, c4_B0b_sub_51, c4_B0b_sub_52⟩
