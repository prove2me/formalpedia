-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P02_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:40:56.58639+00:00
-- url     : https://prove2.me/submissions/6814d32f-22a0-486c-ad0d-f3534d7ac07c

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
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

private theorem c4_B13_sub_79_p0 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14975098 19569618) (.lf 17346720 22686607)) (.spT (.lf 14967775 19520247) (.lf 17338237 22635712))) (.lf 26879323 35149303)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_79_p1 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14951599 19480062) (.lf 17319500 22592160)) (.spT (.lf 14944313 19447817) (.lf 17311059 22558398))) (.lf 26965752 35160107)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_79_p2 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14869438 19350685) (.lf 17302619 22527338)) (.spT (.lf 14862185 19310034) (.lf 17294179 22485137))) (.lf 26965752 35095285)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_79_p3 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14854932 19269719) (.lf 17285738 22443273)) (.spT (.lf 14847678 19229067) (.lf 17277298 22401071))) (.lf 26965752 35019660)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_79_p4 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14840425 19199557) (.lf 17268858 22370011)) (.spT (.lf 14833171 19158905) (.lf 17260418 22327809))) (.lf 26965752 34954839)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_79_p5 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14825918 19127031) (.lf 17251977 22294386)) (.spT (.lf 14818665 19086379) (.lf 17243537 22252184))) (.lf 26965752 34879214)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_79_p6 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14816721 19050281) (.lf 17241276 22215672)) (.spT (.lf 14802294 19019788) (.lf 17224488 22182096))) (.lf 27038972 34811311)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_79_p7 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14795091 18987008) (.lf 17216106 22147778)) (.spT (.lf 14795091 18953416) (.lf 17216106 22114185))) (.lf 27052181 34749571)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_79_p8 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14787860 18915508) (.lf 17207691 22074733)) (.spT (.lf 14780643 18883458) (.lf 17199293 22041141))) (.lf 27052155 34684912)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_79_p9 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14773426 18845372) (.lf 17190895 22001513)) (.spT (.lf 14766209 18813322) (.lf 17182497 21967921))) (.lf 27052155 34620090)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_79_p10 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14699089 18782008) (.lf 17182497 21936607)) (.spT (.lf 14691905 18749958) (.lf 17174099 21903015))) (.lf 27138584 34555184)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_79_p11 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14682452 18708613) (.lf 17163049 21859641)) (.spT (.lf 14682452 18683520) (.lf 17163049 21834549))) (.lf 27165112 34507281)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_79_p12 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14682452 18654542) (.lf 17163049 21805571)) (.spT (.lf 14682452 18621086) (.lf 17163049 21772114))) (.lf 27165112 34453211)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_79_p13 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14668145 18589636) (.lf 17146325 21737594)) (.spT (.lf 14660987 18557699) (.lf 17137957 21704121))) (.lf 27178376 34391409)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_79_p14 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14594035 18461824) (.lf 17137949 21675190)) (.spT (.lf 14586909 18429921) (.lf 17129581 21641717))) (.lf 27178363 34337367)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_79_p15 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14586905 18394924) (.lf 17129577 21606720)) (.spT (.lf 14572646 18364575) (.lf 17112832 21573231))) (.lf 27191640 34286331)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_79 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14975098 19569618) (.lf 17346720 22686607)) (.spT (.lf 14967775 19520247) (.lf 17338237 22635712))) (.lf 26879323 35149303)) (.spT (.spC (.spT (.lf 14951599 19480062) (.lf 17319500 22592160)) (.spT (.lf 14944313 19447817) (.lf 17311059 22558398))) (.lf 26965752 35160107))) (.spC (.spT (.spC (.spT (.lf 14869438 19350685) (.lf 17302619 22527338)) (.spT (.lf 14862185 19310034) (.lf 17294179 22485137))) (.lf 26965752 35095285)) (.spT (.spC (.spT (.lf 14854932 19269719) (.lf 17285738 22443273)) (.spT (.lf 14847678 19229067) (.lf 17277298 22401071))) (.lf 26965752 35019660)))) (.spC (.spC (.spT (.spC (.spT (.lf 14840425 19199557) (.lf 17268858 22370011)) (.spT (.lf 14833171 19158905) (.lf 17260418 22327809))) (.lf 26965752 34954839)) (.spT (.spC (.spT (.lf 14825918 19127031) (.lf 17251977 22294386)) (.spT (.lf 14818665 19086379) (.lf 17243537 22252184))) (.lf 26965752 34879214))) (.spC (.spT (.spC (.spT (.lf 14816721 19050281) (.lf 17241276 22215672)) (.spT (.lf 14802294 19019788) (.lf 17224488 22182096))) (.lf 27038972 34811311)) (.spT (.spC (.spT (.lf 14795091 18987008) (.lf 17216106 22147778)) (.spT (.lf 14795091 18953416) (.lf 17216106 22114185))) (.lf 27052181 34749571))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14787860 18915508) (.lf 17207691 22074733)) (.spT (.lf 14780643 18883458) (.lf 17199293 22041141))) (.lf 27052155 34684912)) (.spT (.spC (.spT (.lf 14773426 18845372) (.lf 17190895 22001513)) (.spT (.lf 14766209 18813322) (.lf 17182497 21967921))) (.lf 27052155 34620090))) (.spC (.spT (.spC (.spT (.lf 14699089 18782008) (.lf 17182497 21936607)) (.spT (.lf 14691905 18749958) (.lf 17174099 21903015))) (.lf 27138584 34555184)) (.spT (.spC (.spT (.lf 14682452 18708613) (.lf 17163049 21859641)) (.spT (.lf 14682452 18683520) (.lf 17163049 21834549))) (.lf 27165112 34507281)))) (.spC (.spC (.spT (.spC (.spT (.lf 14682452 18654542) (.lf 17163049 21805571)) (.spT (.lf 14682452 18621086) (.lf 17163049 21772114))) (.lf 27165112 34453211)) (.spT (.spC (.spT (.lf 14668145 18589636) (.lf 17146325 21737594)) (.spT (.lf 14660987 18557699) (.lf 17137957 21704121))) (.lf 27178376 34391409))) (.spC (.spT (.spC (.spT (.lf 14594035 18461824) (.lf 17137949 21675190)) (.spT (.lf 14586909 18429921) (.lf 17129581 21641717))) (.lf 27178363 34337367)) (.spT (.spC (.spT (.lf 14586905 18394924) (.lf 17129577 21606720)) (.spT (.lf 14572646 18364575) (.lf 17112832 21573231))) (.lf 27191640 34286331)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩) (by decide +kernel) c4_B13_sub_79_p0 c4_B13_sub_79_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩) (by decide +kernel) c4_B13_sub_79_p2 c4_B13_sub_79_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩) (by decide +kernel) c4_B13_sub_79_p4 c4_B13_sub_79_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩) (by decide +kernel) c4_B13_sub_79_p6 c4_B13_sub_79_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩) (by decide +kernel) c4_B13_sub_79_p8 c4_B13_sub_79_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩) (by decide +kernel) c4_B13_sub_79_p10 c4_B13_sub_79_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩) (by decide +kernel) c4_B13_sub_79_p12 c4_B13_sub_79_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩) (by decide +kernel) c4_B13_sub_79_p14 c4_B13_sub_79_p15))))

private theorem c4_B13_sub_80_p0 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14572535 18350015) (.lf 17112702 21558647)) (.spT (.lf 14572535 18316526) (.lf 17112702 21525158))) (.lf 27364627 34319008)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_80_p1 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14566582 18284735) (.lf 17105712 21492056)) (.spT (.lf 14566582 18284962) (.lf 17105712 21458873))) (.lf 27391351 34271142)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_80_p2 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14552454 18227914) (.lf 17089120 21432124)) (.spT (.lf 14526125 18201472) (.lf 17097416 21407237))) (.lf 27391351 34227802)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_80_p3 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14499860 18164315) (.lf 17105825 21371657)) (.spT (.lf 14519159 18150822) (.lf 17089217 21355050))) (.lf 27418126 34179843)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_80_p4 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14519197 18112624) (.lf 17089262 21316860)) (.spT (.lf 14512139 18089258) (.lf 17080954 21291937))) (.lf 27431527 34139614)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_80_p5 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14478802 18065108) (.lf 17080983 21267792)) (.spT (.lf 14478802 18031860) (.lf 17080983 21234545))) (.lf 27444921 34088495)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_80_p6 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14471746 18006635) (.lf 17072659 21207758)) (.spT (.lf 14471746 17981699) (.lf 17072659 21182822))) (.lf 27444902 34045076)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_80_p7 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14471787 17956891) (.lf 17072707 21158024)) (.spT (.lf 14471787 17931931) (.lf 17072707 21133064))) (.lf 27471729 34007890)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_80_p8 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14464714 17900554) (.lf 17064363 21100122)) (.spT (.lf 14471773 17874008) (.lf 17072691 21075138))) (.lf 27498505 33970841)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_80_p9 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14464707 17817436) (.lf 17064355 21050331)) (.spT (.lf 14464707 17792427) (.lf 17064355 21025322))) (.lf 27525359 33933619)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_80_p10 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14457641 17767126) (.lf 17056019 20998442)) (.spT (.lf 14457641 17742117) (.lf 17056019 20973433))) (.lf 27525359 33890066)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_80_p11 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14424314 17719787) (.lf 17056002 20951100)) (.spT (.lf 14424314 17694754) (.lf 17056002 20926067))) (.lf 27552266 33863670)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_80_p12 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14423899 17670099) (.lf 17055511 20901319)) (.spT (.lf 14416907 17646864) (.lf 17047244 20876517))) (.lf 27579146 33826402)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_80_p13 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14390923 17623143) (.lf 17055909 20854438)) (.spT (.lf 14390923 17598073) (.lf 17055909 20829368))) (.lf 27592612 33785917)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_80_p14 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14383810 17544009) (.lf 17047478 20807002)) (.spT (.lf 14397926 17524077) (.lf 17064208 20790273))) (.lf 27619571 33759481)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_80_p15 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14383734 17504898) (.lf 17047389 20767874)) (.spT (.lf 14383734 17504701) (.lf 17047389 20734382))) (.lf 27646557 33733008)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_80 :
    evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14572535 18350015) (.lf 17112702 21558647)) (.spT (.lf 14572535 18316526) (.lf 17112702 21525158))) (.lf 27364627 34319008)) (.spT (.spC (.spT (.lf 14566582 18284735) (.lf 17105712 21492056)) (.spT (.lf 14566582 18284962) (.lf 17105712 21458873))) (.lf 27391351 34271142))) (.spC (.spT (.spC (.spT (.lf 14552454 18227914) (.lf 17089120 21432124)) (.spT (.lf 14526125 18201472) (.lf 17097416 21407237))) (.lf 27391351 34227802)) (.spT (.spC (.spT (.lf 14499860 18164315) (.lf 17105825 21371657)) (.spT (.lf 14519159 18150822) (.lf 17089217 21355050))) (.lf 27418126 34179843)))) (.spC (.spC (.spT (.spC (.spT (.lf 14519197 18112624) (.lf 17089262 21316860)) (.spT (.lf 14512139 18089258) (.lf 17080954 21291937))) (.lf 27431527 34139614)) (.spT (.spC (.spT (.lf 14478802 18065108) (.lf 17080983 21267792)) (.spT (.lf 14478802 18031860) (.lf 17080983 21234545))) (.lf 27444921 34088495))) (.spC (.spT (.spC (.spT (.lf 14471746 18006635) (.lf 17072659 21207758)) (.spT (.lf 14471746 17981699) (.lf 17072659 21182822))) (.lf 27444902 34045076)) (.spT (.spC (.spT (.lf 14471787 17956891) (.lf 17072707 21158024)) (.spT (.lf 14471787 17931931) (.lf 17072707 21133064))) (.lf 27471729 34007890))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14464714 17900554) (.lf 17064363 21100122)) (.spT (.lf 14471773 17874008) (.lf 17072691 21075138))) (.lf 27498505 33970841)) (.spT (.spC (.spT (.lf 14464707 17817436) (.lf 17064355 21050331)) (.spT (.lf 14464707 17792427) (.lf 17064355 21025322))) (.lf 27525359 33933619))) (.spC (.spT (.spC (.spT (.lf 14457641 17767126) (.lf 17056019 20998442)) (.spT (.lf 14457641 17742117) (.lf 17056019 20973433))) (.lf 27525359 33890066)) (.spT (.spC (.spT (.lf 14424314 17719787) (.lf 17056002 20951100)) (.spT (.lf 14424314 17694754) (.lf 17056002 20926067))) (.lf 27552266 33863670)))) (.spC (.spC (.spT (.spC (.spT (.lf 14423899 17670099) (.lf 17055511 20901319)) (.spT (.lf 14416907 17646864) (.lf 17047244 20876517))) (.lf 27579146 33826402)) (.spT (.spC (.spT (.lf 14390923 17623143) (.lf 17055909 20854438)) (.spT (.lf 14390923 17598073) (.lf 17055909 20829368))) (.lf 27592612 33785917))) (.spC (.spT (.spC (.spT (.lf 14383810 17544009) (.lf 17047478 20807002)) (.spT (.lf 14397926 17524077) (.lf 17064208 20790273))) (.lf 27619571 33759481)) (.spT (.spC (.spT (.lf 14383734 17504898) (.lf 17047389 20767874)) (.spT (.lf 14383734 17504701) (.lf 17047389 20734382))) (.lf 27646557 33733008)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩) (by decide +kernel) c4_B13_sub_80_p0 c4_B13_sub_80_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩) (by decide +kernel) c4_B13_sub_80_p2 c4_B13_sub_80_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩) (by decide +kernel) c4_B13_sub_80_p4 c4_B13_sub_80_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩) (by decide +kernel) c4_B13_sub_80_p6 c4_B13_sub_80_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩) (by decide +kernel) c4_B13_sub_80_p8 c4_B13_sub_80_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) c4_B13_sub_80_p10 c4_B13_sub_80_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) c4_B13_sub_80_p12 c4_B13_sub_80_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) c4_B13_sub_80_p14 c4_B13_sub_80_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14975098 19569618) (.lf 17346720 22686607)) (.spT (.lf 14967775 19520247) (.lf 17338237 22635712))) (.lf 26879323 35149303)) (.spT (.spC (.spT (.lf 14951599 19480062) (.lf 17319500 22592160)) (.spT (.lf 14944313 19447817) (.lf 17311059 22558398))) (.lf 26965752 35160107))) (.spC (.spT (.spC (.spT (.lf 14869438 19350685) (.lf 17302619 22527338)) (.spT (.lf 14862185 19310034) (.lf 17294179 22485137))) (.lf 26965752 35095285)) (.spT (.spC (.spT (.lf 14854932 19269719) (.lf 17285738 22443273)) (.spT (.lf 14847678 19229067) (.lf 17277298 22401071))) (.lf 26965752 35019660)))) (.spC (.spC (.spT (.spC (.spT (.lf 14840425 19199557) (.lf 17268858 22370011)) (.spT (.lf 14833171 19158905) (.lf 17260418 22327809))) (.lf 26965752 34954839)) (.spT (.spC (.spT (.lf 14825918 19127031) (.lf 17251977 22294386)) (.spT (.lf 14818665 19086379) (.lf 17243537 22252184))) (.lf 26965752 34879214))) (.spC (.spT (.spC (.spT (.lf 14816721 19050281) (.lf 17241276 22215672)) (.spT (.lf 14802294 19019788) (.lf 17224488 22182096))) (.lf 27038972 34811311)) (.spT (.spC (.spT (.lf 14795091 18987008) (.lf 17216106 22147778)) (.spT (.lf 14795091 18953416) (.lf 17216106 22114185))) (.lf 27052181 34749571))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14787860 18915508) (.lf 17207691 22074733)) (.spT (.lf 14780643 18883458) (.lf 17199293 22041141))) (.lf 27052155 34684912)) (.spT (.spC (.spT (.lf 14773426 18845372) (.lf 17190895 22001513)) (.spT (.lf 14766209 18813322) (.lf 17182497 21967921))) (.lf 27052155 34620090))) (.spC (.spT (.spC (.spT (.lf 14699089 18782008) (.lf 17182497 21936607)) (.spT (.lf 14691905 18749958) (.lf 17174099 21903015))) (.lf 27138584 34555184)) (.spT (.spC (.spT (.lf 14682452 18708613) (.lf 17163049 21859641)) (.spT (.lf 14682452 18683520) (.lf 17163049 21834549))) (.lf 27165112 34507281)))) (.spC (.spC (.spT (.spC (.spT (.lf 14682452 18654542) (.lf 17163049 21805571)) (.spT (.lf 14682452 18621086) (.lf 17163049 21772114))) (.lf 27165112 34453211)) (.spT (.spC (.spT (.lf 14668145 18589636) (.lf 17146325 21737594)) (.spT (.lf 14660987 18557699) (.lf 17137957 21704121))) (.lf 27178376 34391409))) (.spC (.spT (.spC (.spT (.lf 14594035 18461824) (.lf 17137949 21675190)) (.spT (.lf 14586909 18429921) (.lf 17129581 21641717))) (.lf 27178363 34337367)) (.spT (.spC (.spT (.lf 14586905 18394924) (.lf 17129577 21606720)) (.spT (.lf 14572646 18364575) (.lf 17112832 21573231))) (.lf 27191640 34286331)))))) = true) ∧
    (evalC4Tree fn4_B13_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14572535 18350015) (.lf 17112702 21558647)) (.spT (.lf 14572535 18316526) (.lf 17112702 21525158))) (.lf 27364627 34319008)) (.spT (.spC (.spT (.lf 14566582 18284735) (.lf 17105712 21492056)) (.spT (.lf 14566582 18284962) (.lf 17105712 21458873))) (.lf 27391351 34271142))) (.spC (.spT (.spC (.spT (.lf 14552454 18227914) (.lf 17089120 21432124)) (.spT (.lf 14526125 18201472) (.lf 17097416 21407237))) (.lf 27391351 34227802)) (.spT (.spC (.spT (.lf 14499860 18164315) (.lf 17105825 21371657)) (.spT (.lf 14519159 18150822) (.lf 17089217 21355050))) (.lf 27418126 34179843)))) (.spC (.spC (.spT (.spC (.spT (.lf 14519197 18112624) (.lf 17089262 21316860)) (.spT (.lf 14512139 18089258) (.lf 17080954 21291937))) (.lf 27431527 34139614)) (.spT (.spC (.spT (.lf 14478802 18065108) (.lf 17080983 21267792)) (.spT (.lf 14478802 18031860) (.lf 17080983 21234545))) (.lf 27444921 34088495))) (.spC (.spT (.spC (.spT (.lf 14471746 18006635) (.lf 17072659 21207758)) (.spT (.lf 14471746 17981699) (.lf 17072659 21182822))) (.lf 27444902 34045076)) (.spT (.spC (.spT (.lf 14471787 17956891) (.lf 17072707 21158024)) (.spT (.lf 14471787 17931931) (.lf 17072707 21133064))) (.lf 27471729 34007890))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14464714 17900554) (.lf 17064363 21100122)) (.spT (.lf 14471773 17874008) (.lf 17072691 21075138))) (.lf 27498505 33970841)) (.spT (.spC (.spT (.lf 14464707 17817436) (.lf 17064355 21050331)) (.spT (.lf 14464707 17792427) (.lf 17064355 21025322))) (.lf 27525359 33933619))) (.spC (.spT (.spC (.spT (.lf 14457641 17767126) (.lf 17056019 20998442)) (.spT (.lf 14457641 17742117) (.lf 17056019 20973433))) (.lf 27525359 33890066)) (.spT (.spC (.spT (.lf 14424314 17719787) (.lf 17056002 20951100)) (.spT (.lf 14424314 17694754) (.lf 17056002 20926067))) (.lf 27552266 33863670)))) (.spC (.spC (.spT (.spC (.spT (.lf 14423899 17670099) (.lf 17055511 20901319)) (.spT (.lf 14416907 17646864) (.lf 17047244 20876517))) (.lf 27579146 33826402)) (.spT (.spC (.spT (.lf 14390923 17623143) (.lf 17055909 20854438)) (.spT (.lf 14390923 17598073) (.lf 17055909 20829368))) (.lf 27592612 33785917))) (.spC (.spT (.spC (.spT (.lf 14383810 17544009) (.lf 17047478 20807002)) (.spT (.lf 14397926 17524077) (.lf 17064208 20790273))) (.lf 27619571 33759481)) (.spT (.spC (.spT (.lf 14383734 17504898) (.lf 17047389 20767874)) (.spT (.lf 14383734 17504701) (.lf 17047389 20734382))) (.lf 27646557 33733008)))))) = true) :=
  ⟨c4_B13_sub_79, c4_B13_sub_80⟩
