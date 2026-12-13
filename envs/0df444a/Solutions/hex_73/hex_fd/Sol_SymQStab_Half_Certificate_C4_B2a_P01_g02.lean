-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P01_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:12.706104+00:00
-- url     : https://prove2.me/submissions/b8f6a760-e64e-417b-9ab5-d071a4538a63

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_30_p0 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14292404 14292404) (.lf 15500263 17757206)) (.spT (.lf 14230058 14230058) (.lf 15454985 17689289))) (.lf 26108748 26108748)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_30_p1 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14168475 14168475) (.lf 15394761 17625745)) (.spT (.lf 14107642 14107642) (.lf 15334684 17558158))) (.lf 26005259 26005259)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_30_p2 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14047544 14047544) (.lf 15287220 17496991)) (.spT (.lf 13988169 13988169) (.lf 15242608 17437508))) (.lf 24072130 27619074)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_30_p3 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13929504 13929504) (.lf 15183125 17364557)) (.spT (.lf 13871536 13871536) (.lf 15131381 17305421))) (.lf 24007953 27550853)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_30_p4 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13814252 13814252) (.lf 15079425 17242557)) (.spT (.lf 13757642 13757642) (.lf 15049973 17198379))) (.lf 23913836 27339685)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_30_p5 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13701692 13701692) (.lf 14991356 17133653)) (.spT (.lf 13646392 13646392) (.lf 14947393 17075035))) (.lf 23797410 27352885)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_30_p6 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13591730 13591730) (.lf 14886623 17015700)) (.spT (.lf 13537695 13537695) (.lf 14843094 16957663))) (.lf 23757082 27214689)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_30_p7 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13484277 13484277) (.lf 14792509 16898092)) (.spT (.lf 13431465 13431465) (.lf 14741924 16840280))) (.lf 23664552 27100715)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_30_p8 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13379249 13379249) (.lf 14711632 16793881)) (.spT (.lf 13327619 13327619) (.lf 14661544 16736638))) (.lf 23626463 27040212)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_30_p9 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13276565 13276565) (.lf 14611511 16677673)) (.spT (.lf 13226078 13226078) (.lf 14568746 16627780))) (.lf 23534352 26926823)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_30_p10 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13176148 13176148) (.lf 14526147 16576211)) (.spT (.lf 13126767 13126767) (.lf 14483548 16526512))) (.lf 23516785 26813802)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_30_p11 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13077924 13077924) (.lf 14437838 16472504)) (.spT (.lf 12146341 13836579) (.lf 14395663 16423300))) (.lf 23328357 26751619)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_30_p12 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12113296 13799057) (.lf 14356500 16378740)) (.spT (.lf 12078015 13750817) (.lf 14314684 16322987))) (.lf 23395734 26650873)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_30_p13 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12048485 13706645) (.lf 14279686 16272526)) (.spT (.lf 12013358 13672494) (.lf 14238054 16230894))) (.lf 23293172 26527381)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_30_p14 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11981312 13627451) (.lf 14200073 16179027)) (.spT (.lf 11890835 13537952) (.lf 14158390 16137343))) (.lf 23202359 26498145)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_30_p15 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11861138 13491379) (.lf 14123030 16084279)) (.spT (.lf 11826591 13457796) (.lf 14081895 16043144))) (.lf 23134516 26401074)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_30 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14292404 14292404) (.lf 15500263 17757206)) (.spT (.lf 14230058 14230058) (.lf 15454985 17689289))) (.lf 26108748 26108748)) (.spT (.spC (.spT (.lf 14168475 14168475) (.lf 15394761 17625745)) (.spT (.lf 14107642 14107642) (.lf 15334684 17558158))) (.lf 26005259 26005259))) (.spC (.spT (.spC (.spT (.lf 14047544 14047544) (.lf 15287220 17496991)) (.spT (.lf 13988169 13988169) (.lf 15242608 17437508))) (.lf 24072130 27619074)) (.spT (.spC (.spT (.lf 13929504 13929504) (.lf 15183125 17364557)) (.spT (.lf 13871536 13871536) (.lf 15131381 17305421))) (.lf 24007953 27550853)))) (.spC (.spC (.spT (.spC (.spT (.lf 13814252 13814252) (.lf 15079425 17242557)) (.spT (.lf 13757642 13757642) (.lf 15049973 17198379))) (.lf 23913836 27339685)) (.spT (.spC (.spT (.lf 13701692 13701692) (.lf 14991356 17133653)) (.spT (.lf 13646392 13646392) (.lf 14947393 17075035))) (.lf 23797410 27352885))) (.spC (.spT (.spC (.spT (.lf 13591730 13591730) (.lf 14886623 17015700)) (.spT (.lf 13537695 13537695) (.lf 14843094 16957663))) (.lf 23757082 27214689)) (.spT (.spC (.spT (.lf 13484277 13484277) (.lf 14792509 16898092)) (.spT (.lf 13431465 13431465) (.lf 14741924 16840280))) (.lf 23664552 27100715))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13379249 13379249) (.lf 14711632 16793881)) (.spT (.lf 13327619 13327619) (.lf 14661544 16736638))) (.lf 23626463 27040212)) (.spT (.spC (.spT (.lf 13276565 13276565) (.lf 14611511 16677673)) (.spT (.lf 13226078 13226078) (.lf 14568746 16627780))) (.lf 23534352 26926823))) (.spC (.spT (.spC (.spT (.lf 13176148 13176148) (.lf 14526147 16576211)) (.spT (.lf 13126767 13126767) (.lf 14483548 16526512))) (.lf 23516785 26813802)) (.spT (.spC (.spT (.lf 13077924 13077924) (.lf 14437838 16472504)) (.spT (.lf 12146341 13836579) (.lf 14395663 16423300))) (.lf 23328357 26751619)))) (.spC (.spC (.spT (.spC (.spT (.lf 12113296 13799057) (.lf 14356500 16378740)) (.spT (.lf 12078015 13750817) (.lf 14314684 16322987))) (.lf 23395734 26650873)) (.spT (.spC (.spT (.lf 12048485 13706645) (.lf 14279686 16272526)) (.spT (.lf 12013358 13672494) (.lf 14238054 16230894))) (.lf 23293172 26527381))) (.spC (.spT (.spC (.spT (.lf 11981312 13627451) (.lf 14200073 16179027)) (.spT (.lf 11890835 13537952) (.lf 14158390 16137343))) (.lf 23202359 26498145)) (.spT (.spC (.spT (.lf 11861138 13491379) (.lf 14123030 16084279)) (.spT (.lf 11826591 13457796) (.lf 14081895 16043144))) (.lf 23134516 26401074)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩) (by decide +kernel) c4_B2a_sub_30_p0 c4_B2a_sub_30_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩) (by decide +kernel) c4_B2a_sub_30_p2 c4_B2a_sub_30_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩) (by decide +kernel) c4_B2a_sub_30_p4 c4_B2a_sub_30_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩) (by decide +kernel) c4_B2a_sub_30_p6 c4_B2a_sub_30_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩) (by decide +kernel) c4_B2a_sub_30_p8 c4_B2a_sub_30_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩) (by decide +kernel) c4_B2a_sub_30_p10 c4_B2a_sub_30_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩) (by decide +kernel) c4_B2a_sub_30_p12 c4_B2a_sub_30_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩) (by decide +kernel) c4_B2a_sub_30_p14 c4_B2a_sub_30_p15))))

private theorem c4_B2a_sub_31_p0 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11735436 13415798) (.lf 14038653 15993207)) (.spT (.lf 11755867 13375522) (.lf 13997684 15945410))) (.lf 23041040 26292976)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_31_p1 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11678313 13283073) (.lf 13970318 15902507)) (.spT (.lf 11644199 13243114) (.lf 13929509 15854897))) (.lf 23023385 26254700)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_31_p2 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11610107 13203455) (.lf 13888726 15807591)) (.spT (.lf 11587453 13174661) (.lf 13861626 15773716))) (.lf 22933581 26153279)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_31_p3 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11553539 13136963) (.lf 13821055 15728411)) (.spT (.lf 11519657 13097276) (.lf 13780524 15681125))) (.lf 22866458 26057329)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_31_p4 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11493728 13061125) (.lf 13749506 15639158)) (.spT (.lf 11465749 13027237) (.lf 13716036 15598994))) (.lf 22848904 26037194)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_31_p5 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11432191 12989832) (.lf 13675892 15554062)) (.spT (.spC (.lf 11409873 12954792) (.lf 11409873 12954792)) (.lf 13649194 15514016))) (.lf 22782029 25941688)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_31_p6 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 11376560 12922708) (.lf 11309900 12856049)) (.lf 13609342 15474460)) (.spT (.lf 11242708 12782987) (.lf 13576100 15434569))) (.spC (.lf 22764234 25912500) (.lf 22764234 25912500))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_31_p7 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11211511 12749815) (.lf 13538428 15394039)) (.spT (.spC (.lf 11189656 12715383) (.lf 11189656 12715383)) (.lf 13512037 15354453))) (.spC (.lf 22708712 25837709) (.lf 22708712 25837709))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_31 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11735436 13415798) (.lf 14038653 15993207)) (.spT (.lf 11755867 13375522) (.lf 13997684 15945410))) (.lf 23041040 26292976)) (.spT (.spC (.spT (.lf 11678313 13283073) (.lf 13970318 15902507)) (.spT (.lf 11644199 13243114) (.lf 13929509 15854897))) (.lf 23023385 26254700))) (.spC (.spT (.spC (.spT (.lf 11610107 13203455) (.lf 13888726 15807591)) (.spT (.lf 11587453 13174661) (.lf 13861626 15773716))) (.lf 22933581 26153279)) (.spT (.spC (.spT (.lf 11553539 13136963) (.lf 13821055 15728411)) (.spT (.lf 11519657 13097276) (.lf 13780524 15681125))) (.lf 22866458 26057329)))) (.spC (.spC (.spT (.spC (.spT (.lf 11493728 13061125) (.lf 13749506 15639158)) (.spT (.lf 11465749 13027237) (.lf 13716036 15598994))) (.lf 22848904 26037194)) (.spT (.spC (.spT (.lf 11432191 12989832) (.lf 13675892 15554062)) (.spT (.spC (.lf 11409873 12954792) (.lf 11409873 12954792)) (.lf 13649194 15514016))) (.lf 22782029 25941688))) (.spC (.spT (.spC (.spT (.spC (.lf 11376560 12922708) (.lf 11309900 12856049)) (.lf 13609342 15474460)) (.spT (.lf 11242708 12782987) (.lf 13576100 15434569))) (.spC (.lf 22764234 25912500) (.lf 22764234 25912500))) (.spT (.spC (.spT (.lf 11211511 12749815) (.lf 13538428 15394039)) (.spT (.spC (.lf 11189656 12715383) (.lf 11189656 12715383)) (.lf 13512037 15354453))) (.spC (.lf 22708712 25837709) (.lf 22708712 25837709)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩) (by decide +kernel) c4_B2a_sub_31_p0 c4_B2a_sub_31_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩) (by decide +kernel) c4_B2a_sub_31_p2 c4_B2a_sub_31_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩) (by decide +kernel) c4_B2a_sub_31_p4 c4_B2a_sub_31_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩) (by decide +kernel) c4_B2a_sub_31_p6 c4_B2a_sub_31_p7)))

private theorem c4_B2a_sub_32_p0 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 11162404 12682460) (.lf 11162404 12682460)) (.lf 13479130 15315103)) (.spT (.spC (.lf 11140624 12648146) (.spT (.lf 10695772 10695772) (.lf 11146064 12653586))) (.lf 13452829 15275652))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_32_p1 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 22631306 25749474) (.lf 22631306 25749474)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_32_p2 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209707082885864938510938537984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10676980 10676980) (.lf 11125570 12631304)) (.spT (.lf 10658276 10658276) (.lf 11109305 12615039))) (.lf 13408463 15233879)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_32_p3 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209707082885864938510938537984, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10639659 10639659) (.lf 11093103 12594047)) (.spT (.lf 10621128 10621128) (.lf 11076869 12577813))) (.lf 13382376 15207793)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_32_p4 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 22635396 25663812) (.lf 22635396 25663812)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_32_p5 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209726425698978772577733836800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10602683 10602683) (.lf 11060659 12553114)) (.spT (.lf 10584323 10584323) (.lf 11044472 12536928))) (.lf 13343237 15164610)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_32_p6 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209726425698978772577733836800, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10566047 10566047) (.lf 11028326 12517917)) (.spT (.lf 10547856 10547856) (.lf 11012163 12496366))) (.lf 13323729 15125595)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_32_p7 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 22569194 25587174) (.spT (.lf 21656686 21656686) (.lf 22525114 25620235))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_32_p8 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209745768512092606644529135616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10529748 10529748) (.lf 10996042 12477470)) (.spT (.lf 10511722 10511722) (.lf 10979911 12461339))) (.lf 16691596 16691596)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_32_p9 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209745768512092606644529135616, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10493779 10493779) (.lf 10969251 12440868)) (.spT (.lf 10475918 10475918) (.lf 10947806 12419423))) (.lf 16660047 16660047)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_32_p10 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21628293 21628293) (.lf 22503186 25597538)) (.spT (.lf 21600214 21600214) (.lf 22470239 25564591))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_32 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 11162404 12682460) (.lf 11162404 12682460)) (.lf 13479130 15315103)) (.spT (.spC (.lf 11140624 12648146) (.spT (.lf 10695772 10695772) (.lf 11146064 12653586))) (.lf 13452829 15275652))) (.spC (.lf 22631306 25749474) (.lf 22631306 25749474))) (.spT (.spC (.spT (.spC (.spT (.lf 10676980 10676980) (.lf 11125570 12631304)) (.spT (.lf 10658276 10658276) (.lf 11109305 12615039))) (.lf 13408463 15233879)) (.spT (.spC (.spT (.lf 10639659 10639659) (.lf 11093103 12594047)) (.spT (.lf 10621128 10621128) (.lf 11076869 12577813))) (.lf 13382376 15207793))) (.spC (.lf 22635396 25663812) (.lf 22635396 25663812)))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10602683 10602683) (.lf 11060659 12553114)) (.spT (.lf 10584323 10584323) (.lf 11044472 12536928))) (.lf 13343237 15164610)) (.spT (.spC (.spT (.lf 10566047 10566047) (.lf 11028326 12517917)) (.spT (.lf 10547856 10547856) (.lf 11012163 12496366))) (.lf 13323729 15125595))) (.spC (.lf 22569194 25587174) (.spT (.lf 21656686 21656686) (.lf 22525114 25620235)))) (.spT (.spC (.spT (.spC (.spT (.lf 10529748 10529748) (.lf 10996042 12477470)) (.spT (.lf 10511722 10511722) (.lf 10979911 12461339))) (.lf 16691596 16691596)) (.spT (.spC (.spT (.lf 10493779 10493779) (.lf 10969251 12440868)) (.spT (.lf 10475918 10475918) (.lf 10947806 12419423))) (.lf 16660047 16660047))) (.spC (.spT (.lf 21628293 21628293) (.lf 22503186 25597538)) (.spT (.lf 21600214 21600214) (.lf 22470239 25564591)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_32_p0 c4_B2a_sub_32_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209707082885864938510938537984, 0, true⟩) (by decide +kernel) c4_B2a_sub_32_p2 c4_B2a_sub_32_p3) c4_B2a_sub_32_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209726425698978772577733836800, 0, true⟩) (by decide +kernel) c4_B2a_sub_32_p5 c4_B2a_sub_32_p6) c4_B2a_sub_32_p7) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209745768512092606644529135616, 0, true⟩) (by decide +kernel) c4_B2a_sub_32_p8 c4_B2a_sub_32_p9) c4_B2a_sub_32_p10)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14292404 14292404) (.lf 15500263 17757206)) (.spT (.lf 14230058 14230058) (.lf 15454985 17689289))) (.lf 26108748 26108748)) (.spT (.spC (.spT (.lf 14168475 14168475) (.lf 15394761 17625745)) (.spT (.lf 14107642 14107642) (.lf 15334684 17558158))) (.lf 26005259 26005259))) (.spC (.spT (.spC (.spT (.lf 14047544 14047544) (.lf 15287220 17496991)) (.spT (.lf 13988169 13988169) (.lf 15242608 17437508))) (.lf 24072130 27619074)) (.spT (.spC (.spT (.lf 13929504 13929504) (.lf 15183125 17364557)) (.spT (.lf 13871536 13871536) (.lf 15131381 17305421))) (.lf 24007953 27550853)))) (.spC (.spC (.spT (.spC (.spT (.lf 13814252 13814252) (.lf 15079425 17242557)) (.spT (.lf 13757642 13757642) (.lf 15049973 17198379))) (.lf 23913836 27339685)) (.spT (.spC (.spT (.lf 13701692 13701692) (.lf 14991356 17133653)) (.spT (.lf 13646392 13646392) (.lf 14947393 17075035))) (.lf 23797410 27352885))) (.spC (.spT (.spC (.spT (.lf 13591730 13591730) (.lf 14886623 17015700)) (.spT (.lf 13537695 13537695) (.lf 14843094 16957663))) (.lf 23757082 27214689)) (.spT (.spC (.spT (.lf 13484277 13484277) (.lf 14792509 16898092)) (.spT (.lf 13431465 13431465) (.lf 14741924 16840280))) (.lf 23664552 27100715))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13379249 13379249) (.lf 14711632 16793881)) (.spT (.lf 13327619 13327619) (.lf 14661544 16736638))) (.lf 23626463 27040212)) (.spT (.spC (.spT (.lf 13276565 13276565) (.lf 14611511 16677673)) (.spT (.lf 13226078 13226078) (.lf 14568746 16627780))) (.lf 23534352 26926823))) (.spC (.spT (.spC (.spT (.lf 13176148 13176148) (.lf 14526147 16576211)) (.spT (.lf 13126767 13126767) (.lf 14483548 16526512))) (.lf 23516785 26813802)) (.spT (.spC (.spT (.lf 13077924 13077924) (.lf 14437838 16472504)) (.spT (.lf 12146341 13836579) (.lf 14395663 16423300))) (.lf 23328357 26751619)))) (.spC (.spC (.spT (.spC (.spT (.lf 12113296 13799057) (.lf 14356500 16378740)) (.spT (.lf 12078015 13750817) (.lf 14314684 16322987))) (.lf 23395734 26650873)) (.spT (.spC (.spT (.lf 12048485 13706645) (.lf 14279686 16272526)) (.spT (.lf 12013358 13672494) (.lf 14238054 16230894))) (.lf 23293172 26527381))) (.spC (.spT (.spC (.spT (.lf 11981312 13627451) (.lf 14200073 16179027)) (.spT (.lf 11890835 13537952) (.lf 14158390 16137343))) (.lf 23202359 26498145)) (.spT (.spC (.spT (.lf 11861138 13491379) (.lf 14123030 16084279)) (.spT (.lf 11826591 13457796) (.lf 14081895 16043144))) (.lf 23134516 26401074)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11735436 13415798) (.lf 14038653 15993207)) (.spT (.lf 11755867 13375522) (.lf 13997684 15945410))) (.lf 23041040 26292976)) (.spT (.spC (.spT (.lf 11678313 13283073) (.lf 13970318 15902507)) (.spT (.lf 11644199 13243114) (.lf 13929509 15854897))) (.lf 23023385 26254700))) (.spC (.spT (.spC (.spT (.lf 11610107 13203455) (.lf 13888726 15807591)) (.spT (.lf 11587453 13174661) (.lf 13861626 15773716))) (.lf 22933581 26153279)) (.spT (.spC (.spT (.lf 11553539 13136963) (.lf 13821055 15728411)) (.spT (.lf 11519657 13097276) (.lf 13780524 15681125))) (.lf 22866458 26057329)))) (.spC (.spC (.spT (.spC (.spT (.lf 11493728 13061125) (.lf 13749506 15639158)) (.spT (.lf 11465749 13027237) (.lf 13716036 15598994))) (.lf 22848904 26037194)) (.spT (.spC (.spT (.lf 11432191 12989832) (.lf 13675892 15554062)) (.spT (.spC (.lf 11409873 12954792) (.lf 11409873 12954792)) (.lf 13649194 15514016))) (.lf 22782029 25941688))) (.spC (.spT (.spC (.spT (.spC (.lf 11376560 12922708) (.lf 11309900 12856049)) (.lf 13609342 15474460)) (.spT (.lf 11242708 12782987) (.lf 13576100 15434569))) (.spC (.lf 22764234 25912500) (.lf 22764234 25912500))) (.spT (.spC (.spT (.lf 11211511 12749815) (.lf 13538428 15394039)) (.spT (.spC (.lf 11189656 12715383) (.lf 11189656 12715383)) (.lf 13512037 15354453))) (.spC (.lf 22708712 25837709) (.lf 22708712 25837709)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 11162404 12682460) (.lf 11162404 12682460)) (.lf 13479130 15315103)) (.spT (.spC (.lf 11140624 12648146) (.spT (.lf 10695772 10695772) (.lf 11146064 12653586))) (.lf 13452829 15275652))) (.spC (.lf 22631306 25749474) (.lf 22631306 25749474))) (.spT (.spC (.spT (.spC (.spT (.lf 10676980 10676980) (.lf 11125570 12631304)) (.spT (.lf 10658276 10658276) (.lf 11109305 12615039))) (.lf 13408463 15233879)) (.spT (.spC (.spT (.lf 10639659 10639659) (.lf 11093103 12594047)) (.spT (.lf 10621128 10621128) (.lf 11076869 12577813))) (.lf 13382376 15207793))) (.spC (.lf 22635396 25663812) (.lf 22635396 25663812)))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10602683 10602683) (.lf 11060659 12553114)) (.spT (.lf 10584323 10584323) (.lf 11044472 12536928))) (.lf 13343237 15164610)) (.spT (.spC (.spT (.lf 10566047 10566047) (.lf 11028326 12517917)) (.spT (.lf 10547856 10547856) (.lf 11012163 12496366))) (.lf 13323729 15125595))) (.spC (.lf 22569194 25587174) (.spT (.lf 21656686 21656686) (.lf 22525114 25620235)))) (.spT (.spC (.spT (.spC (.spT (.lf 10529748 10529748) (.lf 10996042 12477470)) (.spT (.lf 10511722 10511722) (.lf 10979911 12461339))) (.lf 16691596 16691596)) (.spT (.spC (.spT (.lf 10493779 10493779) (.lf 10969251 12440868)) (.spT (.lf 10475918 10475918) (.lf 10947806 12419423))) (.lf 16660047 16660047))) (.spC (.spT (.lf 21628293 21628293) (.lf 22503186 25597538)) (.spT (.lf 21600214 21600214) (.lf 22470239 25564591)))))) = true) :=
  ⟨c4_B2a_sub_30, c4_B2a_sub_31, c4_B2a_sub_32⟩
