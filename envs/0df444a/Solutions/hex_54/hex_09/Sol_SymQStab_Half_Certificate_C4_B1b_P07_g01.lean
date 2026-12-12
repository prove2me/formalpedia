-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P07_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:41:22.909119+00:00
-- url     : https://prove2.me/submissions/e8a63cd9-d823-4822-8f6c-8c479089cd01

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

private theorem c4_B1b_sub_134_p0 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17069742 17069742) (.lf 22541886 22541886)) (.spT (.lf 17043193 17043193) (.lf 22521206 22521206))) (.spC (.spT (.lf 28014030 28014030) (.lf 29922074 31308915)) (.spT (.lf 27999220 27999220) (.lf 29922074 31294319)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_134_p1 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17016912 17016912) (.lf 22500823 22500823)) (.spT (.lf 16990897 16990897) (.lf 22480732 22480732))) (.spC (.spT (.lf 27984733 27984733) (.lf 29915850 31279373)) (.spT (.lf 27970567 27970567) (.lf 29915850 31264751)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_134_p2 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16965145 16965145) (.lf 22460931 22460931)) (.spT (.lf 16939653 16939653) (.lf 22441418 22441418))) (.spC (.spT (.lf 27956717 27956717) (.lf 29901285 31252561)) (.spT (.lf 27943182 27943182) (.lf 29886678 31237954)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_134_p3 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16914419 16914419) (.lf 22422189 22422189)) (.spT (.lf 16889441 16889441) (.lf 22403242 22403242))) (.spC (.spT (.lf 27929958 27929958) (.lf 29886692 31219383)) (.spT (.lf 27917044 27917044) (.lf 29872099 31204790)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_134_p4 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16864715 16864715) (.lf 22384575 22384575)) (.spT (.lf 16840240 16840240) (.lf 22366185 22366185))) (.spC (.spT (.lf 27904435 27904435) (.lf 29872091 31192493)) (.spT (.lf 27892129 27892129) (.lf 29872091 31177921)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_134_p5 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16816012 16816012) (.lf 22348069 22348069)) (.spT (.lf 16792030 16792030) (.lf 22330224 22330224))) (.spC (.spT (.lf 27880125 27880125) (.lf 29857477 31165685)) (.spT (.lf 27868419 27868419) (.lf 29857477 31165685)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_134_p6 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16768291 16768291) (.lf 22312650 22312650)) (.spT (.lf 16744793 16744793) (.lf 22295342 22295342))) (.spC (.spT (.lf 27857009 27857009) (.lf 29842912 31139045)) (.spT (.lf 27845892 27845892) (.lf 29842912 31139045)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_134_p7 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16721533 16721533) (.lf 22278299 22278299)) (.spT (.lf 16698510 16698510) (.lf 22261519 22261519))) (.spC (.spT (.lf 27835065 27835065) (.lf 29828319 31126819)) (.spT (.lf 27824528 27824528) (.lf 29828319 31112282)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_134 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17069742 17069742) (.lf 22541886 22541886)) (.spT (.lf 17043193 17043193) (.lf 22521206 22521206))) (.spC (.spT (.lf 28014030 28014030) (.lf 29922074 31308915)) (.spT (.lf 27999220 27999220) (.lf 29922074 31294319)))) (.spT (.spC (.spT (.lf 17016912 17016912) (.lf 22500823 22500823)) (.spT (.lf 16990897 16990897) (.lf 22480732 22480732))) (.spC (.spT (.lf 27984733 27984733) (.lf 29915850 31279373)) (.spT (.lf 27970567 27970567) (.lf 29915850 31264751))))) (.spC (.spT (.spC (.spT (.lf 16965145 16965145) (.lf 22460931 22460931)) (.spT (.lf 16939653 16939653) (.lf 22441418 22441418))) (.spC (.spT (.lf 27956717 27956717) (.lf 29901285 31252561)) (.spT (.lf 27943182 27943182) (.lf 29886678 31237954)))) (.spT (.spC (.spT (.lf 16914419 16914419) (.lf 22422189 22422189)) (.spT (.lf 16889441 16889441) (.lf 22403242 22403242))) (.spC (.spT (.lf 27929958 27929958) (.lf 29886692 31219383)) (.spT (.lf 27917044 27917044) (.lf 29872099 31204790)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16864715 16864715) (.lf 22384575 22384575)) (.spT (.lf 16840240 16840240) (.lf 22366185 22366185))) (.spC (.spT (.lf 27904435 27904435) (.lf 29872091 31192493)) (.spT (.lf 27892129 27892129) (.lf 29872091 31177921)))) (.spT (.spC (.spT (.lf 16816012 16816012) (.lf 22348069 22348069)) (.spT (.lf 16792030 16792030) (.lf 22330224 22330224))) (.spC (.spT (.lf 27880125 27880125) (.lf 29857477 31165685)) (.spT (.lf 27868419 27868419) (.lf 29857477 31165685))))) (.spC (.spT (.spC (.spT (.lf 16768291 16768291) (.lf 22312650 22312650)) (.spT (.lf 16744793 16744793) (.lf 22295342 22295342))) (.spC (.spT (.lf 27857009 27857009) (.lf 29842912 31139045)) (.spT (.lf 27845892 27845892) (.lf 29842912 31139045)))) (.spT (.spC (.spT (.lf 16721533 16721533) (.lf 22278299 22278299)) (.spT (.lf 16698510 16698510) (.lf 22261519 22261519))) (.spC (.spT (.lf 27835065 27835065) (.lf 29828319 31126819)) (.spT (.lf 27824528 27824528) (.lf 29828319 31112282))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩) (by decide +kernel) c4_B1b_sub_134_p0 c4_B1b_sub_134_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩) (by decide +kernel) c4_B1b_sub_134_p2 c4_B1b_sub_134_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩) (by decide +kernel) c4_B1b_sub_134_p4 c4_B1b_sub_134_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩) (by decide +kernel) c4_B1b_sub_134_p6 c4_B1b_sub_134_p7)))

private theorem c4_B1b_sub_135_p0 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16675721 16675721) (.lf 22244998 22244998)) (.spT (.lf 16653163 16653163) (.lf 22228736 22228736))) (.spC (.spT (.lf 27814276 27814276) (.lf 29836439 31100215)) (.spT (.lf 27804308 27804308) (.lf 29821871 31085646)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_135_p1 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16630836 16630836) (.lf 22212729 22212729)) (.spT (.lf 16608736 16608736) (.lf 22196975 22196975))) (.spC (.spT (.lf 27794622 27794622) (.lf 29836425 31081413)) (.spT (.lf 27785215 27785215) (.lf 29836425 31081413)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_135_p2 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16586861 16586861) (.lf 22181473 22181473)) (.spT (.lf 16246259 16874131) (.lf 22166220 22166220))) (.spC (.spT (.lf 27776085 27776085) (.lf 29821871 31069408)) (.spT (.lf 27767229 27767229) (.lf 29821871 31054861)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_135_p3 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16227847 16847097) (.lf 22151214 22151214)) (.spT (.lf 16138355 16757749) (.lf 22136452 22136452))) (.spC (.spT (.lf 27758647 27758647) (.lf 29815049 31042704)) (.spT (.lf 27750335 27750335) (.lf 29815049 31042704)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_135_p4 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16122645 16739641) (.lf 22121934 22121934)) (.spT (.lf 16041200 16722663) (.lf 22107657 22107657))) (.spC (.spT (.lf 27742291 27742291) (.lf 29815120 31030821)) (.spT (.lf 27734514 27734514) (.lf 29815120 31030821)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_135_p5 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16025543 16707299) (.lf 22093619 22093619)) (.spT (.lf 16017726 16690337) (.lf 22079818 22079818))) (.spC (.spT (.lf 27727001 27727001) (.lf 29800576 31016049)) (.spT (.lf 27719751 27719751) (.lf 29800576 31001491)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_135_p6 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16002087 16672181) (.lf 22066252 22066252)) (.spT (.lf 15986460 16656625) (.lf 22052919 22052919))) (.spC (.spT (.lf 27712761 27712761) (.lf 29800569 31004047)) (.spT (.lf 27706030 27706030) (.lf 29800569 30989496)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_135_p7 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15978658 16637112) (.lf 22039818 22039818)) (.spT (.lf 15963039 16621564) (.lf 22026946 22026946))) (.spC (.spT (.lf 27699556 27699556) (.lf 29800569 30992076)) (.spT (.lf 27693336 27693336) (.lf 29800569 30977532)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_135 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16675721 16675721) (.lf 22244998 22244998)) (.spT (.lf 16653163 16653163) (.lf 22228736 22228736))) (.spC (.spT (.lf 27814276 27814276) (.lf 29836439 31100215)) (.spT (.lf 27804308 27804308) (.lf 29821871 31085646)))) (.spT (.spC (.spT (.lf 16630836 16630836) (.lf 22212729 22212729)) (.spT (.lf 16608736 16608736) (.lf 22196975 22196975))) (.spC (.spT (.lf 27794622 27794622) (.lf 29836425 31081413)) (.spT (.lf 27785215 27785215) (.lf 29836425 31081413))))) (.spC (.spT (.spC (.spT (.lf 16586861 16586861) (.lf 22181473 22181473)) (.spT (.lf 16246259 16874131) (.lf 22166220 22166220))) (.spC (.spT (.lf 27776085 27776085) (.lf 29821871 31069408)) (.spT (.lf 27767229 27767229) (.lf 29821871 31054861)))) (.spT (.spC (.spT (.lf 16227847 16847097) (.lf 22151214 22151214)) (.spT (.lf 16138355 16757749) (.lf 22136452 22136452))) (.spC (.spT (.lf 27758647 27758647) (.lf 29815049 31042704)) (.spT (.lf 27750335 27750335) (.lf 29815049 31042704)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16122645 16739641) (.lf 22121934 22121934)) (.spT (.lf 16041200 16722663) (.lf 22107657 22107657))) (.spC (.spT (.lf 27742291 27742291) (.lf 29815120 31030821)) (.spT (.lf 27734514 27734514) (.lf 29815120 31030821)))) (.spT (.spC (.spT (.lf 16025543 16707299) (.lf 22093619 22093619)) (.spT (.lf 16017726 16690337) (.lf 22079818 22079818))) (.spC (.spT (.lf 27727001 27727001) (.lf 29800576 31016049)) (.spT (.lf 27719751 27719751) (.lf 29800576 31001491))))) (.spC (.spT (.spC (.spT (.lf 16002087 16672181) (.lf 22066252 22066252)) (.spT (.lf 15986460 16656625) (.lf 22052919 22052919))) (.spC (.spT (.lf 27712761 27712761) (.lf 29800569 31004047)) (.spT (.lf 27706030 27706030) (.lf 29800569 30989496)))) (.spT (.spC (.spT (.lf 15978658 16637112) (.lf 22039818 22039818)) (.spT (.lf 15963039 16621564) (.lf 22026946 22026946))) (.spC (.spT (.lf 27699556 27699556) (.lf 29800569 30992076)) (.spT (.lf 27693336 27693336) (.lf 29800569 30977532))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩) (by decide +kernel) c4_B1b_sub_135_p0 c4_B1b_sub_135_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩) (by decide +kernel) c4_B1b_sub_135_p2 c4_B1b_sub_135_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩) (by decide +kernel) c4_B1b_sub_135_p4 c4_B1b_sub_135_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩) (by decide +kernel) c4_B1b_sub_135_p6 c4_B1b_sub_135_p7)))

private theorem c4_B1b_sub_136_p0 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 15947776 16604094) (.lf 15947776 16604094)) (.lf 22014302 22014302)) (.spT (.spC (.lf 15947776 16594932) (.lf 15947776 16548210)) (.lf 22001884 22001884))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_136_p1 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27687369 27687369) (.lf 29801136 30973822)) (.spT (.lf 27681653 27681653) (.lf 29801136 30973822))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_136_p2 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 15924392 16538566) (.lf 15924392 16538566)) (.lf 21989691 21989691)) (.spT (.spC (.lf 15916593 16521664) (.spT (.lf 14856087 14856087) (.lf 15908822 16513892))) (.lf 21977720 21977720))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_136_p3 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27676187 27676187) (.lf 29801108 30961837)) (.spT (.lf 27670968 27670968) (.lf 29801108 30961837))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_136_p4 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230336193071768970748124725248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 15885039 16487022) (.spT (.lf 14835912 14835912) (.lf 15892795 16494779))) (.lf 21965970 21965970)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_136_p5 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230336193071768970748124725248, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14825896 14825896) (.lf 15882753 16483548)) (.spT (.lf 14815926 14815926) (.lf 15882753 16475785))) (.lf 21954439 21954439)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_136_p6 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27665995 27665995) (.lf 29815631 30964520)) (.spT (.lf 27661267 27661267) (.lf 29801108 30949997))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_136_p7 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230490935576679643282487115776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14806002 14806002) (.lf 15869549 16463673)) (.spT (.lf 14796125 14796125) (.lf 15861811 16455936))) (.lf 21943126 21943126)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_136_p8 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230490935576679643282487115776, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14786294 14786294) (.lf 15854066 16439137)) (.spT (.lf 14776509 14776509) (.lf 15846333 16431404))) (.lf 21932029 21932029)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_136_p9 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27656781 27656781) (.lf 29808615 30952632)) (.spT (.lf 27652536 27652536) (.lf 29808615 30938070))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_136 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 15947776 16604094) (.lf 15947776 16604094)) (.lf 22014302 22014302)) (.spT (.spC (.lf 15947776 16594932) (.lf 15947776 16548210)) (.lf 22001884 22001884))) (.spC (.spT (.lf 27687369 27687369) (.lf 29801136 30973822)) (.spT (.lf 27681653 27681653) (.lf 29801136 30973822)))) (.spT (.spC (.spT (.spC (.lf 15924392 16538566) (.lf 15924392 16538566)) (.lf 21989691 21989691)) (.spT (.spC (.lf 15916593 16521664) (.spT (.lf 14856087 14856087) (.lf 15908822 16513892))) (.lf 21977720 21977720))) (.spC (.spT (.lf 27676187 27676187) (.lf 29801108 30961837)) (.spT (.lf 27670968 27670968) (.lf 29801108 30961837))))) (.spC (.spT (.spC (.spT (.spC (.lf 15885039 16487022) (.spT (.lf 14835912 14835912) (.lf 15892795 16494779))) (.lf 21965970 21965970)) (.spT (.spC (.spT (.lf 14825896 14825896) (.lf 15882753 16483548)) (.spT (.lf 14815926 14815926) (.lf 15882753 16475785))) (.lf 21954439 21954439))) (.spC (.spT (.lf 27665995 27665995) (.lf 29815631 30964520)) (.spT (.lf 27661267 27661267) (.lf 29801108 30949997)))) (.spT (.spC (.spT (.spC (.spT (.lf 14806002 14806002) (.lf 15869549 16463673)) (.spT (.lf 14796125 14796125) (.lf 15861811 16455936))) (.lf 21943126 21943126)) (.spT (.spC (.spT (.lf 14786294 14786294) (.lf 15854066 16439137)) (.spT (.lf 14776509 14776509) (.lf 15846333 16431404))) (.lf 21932029 21932029))) (.spC (.spT (.lf 27656781 27656781) (.lf 29808615 30952632)) (.spT (.lf 27652536 27652536) (.lf 29808615 30938070)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1b_sub_136_p0 c4_B1b_sub_136_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1b_sub_136_p2 c4_B1b_sub_136_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230336193071768970748124725248, 0, true⟩) (by decide +kernel) c4_B1b_sub_136_p4 c4_B1b_sub_136_p5) c4_B1b_sub_136_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230490935576679643282487115776, 0, true⟩) (by decide +kernel) c4_B1b_sub_136_p7 c4_B1b_sub_136_p8) c4_B1b_sub_136_p9)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17069742 17069742) (.lf 22541886 22541886)) (.spT (.lf 17043193 17043193) (.lf 22521206 22521206))) (.spC (.spT (.lf 28014030 28014030) (.lf 29922074 31308915)) (.spT (.lf 27999220 27999220) (.lf 29922074 31294319)))) (.spT (.spC (.spT (.lf 17016912 17016912) (.lf 22500823 22500823)) (.spT (.lf 16990897 16990897) (.lf 22480732 22480732))) (.spC (.spT (.lf 27984733 27984733) (.lf 29915850 31279373)) (.spT (.lf 27970567 27970567) (.lf 29915850 31264751))))) (.spC (.spT (.spC (.spT (.lf 16965145 16965145) (.lf 22460931 22460931)) (.spT (.lf 16939653 16939653) (.lf 22441418 22441418))) (.spC (.spT (.lf 27956717 27956717) (.lf 29901285 31252561)) (.spT (.lf 27943182 27943182) (.lf 29886678 31237954)))) (.spT (.spC (.spT (.lf 16914419 16914419) (.lf 22422189 22422189)) (.spT (.lf 16889441 16889441) (.lf 22403242 22403242))) (.spC (.spT (.lf 27929958 27929958) (.lf 29886692 31219383)) (.spT (.lf 27917044 27917044) (.lf 29872099 31204790)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16864715 16864715) (.lf 22384575 22384575)) (.spT (.lf 16840240 16840240) (.lf 22366185 22366185))) (.spC (.spT (.lf 27904435 27904435) (.lf 29872091 31192493)) (.spT (.lf 27892129 27892129) (.lf 29872091 31177921)))) (.spT (.spC (.spT (.lf 16816012 16816012) (.lf 22348069 22348069)) (.spT (.lf 16792030 16792030) (.lf 22330224 22330224))) (.spC (.spT (.lf 27880125 27880125) (.lf 29857477 31165685)) (.spT (.lf 27868419 27868419) (.lf 29857477 31165685))))) (.spC (.spT (.spC (.spT (.lf 16768291 16768291) (.lf 22312650 22312650)) (.spT (.lf 16744793 16744793) (.lf 22295342 22295342))) (.spC (.spT (.lf 27857009 27857009) (.lf 29842912 31139045)) (.spT (.lf 27845892 27845892) (.lf 29842912 31139045)))) (.spT (.spC (.spT (.lf 16721533 16721533) (.lf 22278299 22278299)) (.spT (.lf 16698510 16698510) (.lf 22261519 22261519))) (.spC (.spT (.lf 27835065 27835065) (.lf 29828319 31126819)) (.spT (.lf 27824528 27824528) (.lf 29828319 31112282))))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16675721 16675721) (.lf 22244998 22244998)) (.spT (.lf 16653163 16653163) (.lf 22228736 22228736))) (.spC (.spT (.lf 27814276 27814276) (.lf 29836439 31100215)) (.spT (.lf 27804308 27804308) (.lf 29821871 31085646)))) (.spT (.spC (.spT (.lf 16630836 16630836) (.lf 22212729 22212729)) (.spT (.lf 16608736 16608736) (.lf 22196975 22196975))) (.spC (.spT (.lf 27794622 27794622) (.lf 29836425 31081413)) (.spT (.lf 27785215 27785215) (.lf 29836425 31081413))))) (.spC (.spT (.spC (.spT (.lf 16586861 16586861) (.lf 22181473 22181473)) (.spT (.lf 16246259 16874131) (.lf 22166220 22166220))) (.spC (.spT (.lf 27776085 27776085) (.lf 29821871 31069408)) (.spT (.lf 27767229 27767229) (.lf 29821871 31054861)))) (.spT (.spC (.spT (.lf 16227847 16847097) (.lf 22151214 22151214)) (.spT (.lf 16138355 16757749) (.lf 22136452 22136452))) (.spC (.spT (.lf 27758647 27758647) (.lf 29815049 31042704)) (.spT (.lf 27750335 27750335) (.lf 29815049 31042704)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16122645 16739641) (.lf 22121934 22121934)) (.spT (.lf 16041200 16722663) (.lf 22107657 22107657))) (.spC (.spT (.lf 27742291 27742291) (.lf 29815120 31030821)) (.spT (.lf 27734514 27734514) (.lf 29815120 31030821)))) (.spT (.spC (.spT (.lf 16025543 16707299) (.lf 22093619 22093619)) (.spT (.lf 16017726 16690337) (.lf 22079818 22079818))) (.spC (.spT (.lf 27727001 27727001) (.lf 29800576 31016049)) (.spT (.lf 27719751 27719751) (.lf 29800576 31001491))))) (.spC (.spT (.spC (.spT (.lf 16002087 16672181) (.lf 22066252 22066252)) (.spT (.lf 15986460 16656625) (.lf 22052919 22052919))) (.spC (.spT (.lf 27712761 27712761) (.lf 29800569 31004047)) (.spT (.lf 27706030 27706030) (.lf 29800569 30989496)))) (.spT (.spC (.spT (.lf 15978658 16637112) (.lf 22039818 22039818)) (.spT (.lf 15963039 16621564) (.lf 22026946 22026946))) (.spC (.spT (.lf 27699556 27699556) (.lf 29800569 30992076)) (.spT (.lf 27693336 27693336) (.lf 29800569 30977532))))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 15947776 16604094) (.lf 15947776 16604094)) (.lf 22014302 22014302)) (.spT (.spC (.lf 15947776 16594932) (.lf 15947776 16548210)) (.lf 22001884 22001884))) (.spC (.spT (.lf 27687369 27687369) (.lf 29801136 30973822)) (.spT (.lf 27681653 27681653) (.lf 29801136 30973822)))) (.spT (.spC (.spT (.spC (.lf 15924392 16538566) (.lf 15924392 16538566)) (.lf 21989691 21989691)) (.spT (.spC (.lf 15916593 16521664) (.spT (.lf 14856087 14856087) (.lf 15908822 16513892))) (.lf 21977720 21977720))) (.spC (.spT (.lf 27676187 27676187) (.lf 29801108 30961837)) (.spT (.lf 27670968 27670968) (.lf 29801108 30961837))))) (.spC (.spT (.spC (.spT (.spC (.lf 15885039 16487022) (.spT (.lf 14835912 14835912) (.lf 15892795 16494779))) (.lf 21965970 21965970)) (.spT (.spC (.spT (.lf 14825896 14825896) (.lf 15882753 16483548)) (.spT (.lf 14815926 14815926) (.lf 15882753 16475785))) (.lf 21954439 21954439))) (.spC (.spT (.lf 27665995 27665995) (.lf 29815631 30964520)) (.spT (.lf 27661267 27661267) (.lf 29801108 30949997)))) (.spT (.spC (.spT (.spC (.spT (.lf 14806002 14806002) (.lf 15869549 16463673)) (.spT (.lf 14796125 14796125) (.lf 15861811 16455936))) (.lf 21943126 21943126)) (.spT (.spC (.spT (.lf 14786294 14786294) (.lf 15854066 16439137)) (.spT (.lf 14776509 14776509) (.lf 15846333 16431404))) (.lf 21932029 21932029))) (.spC (.spT (.lf 27656781 27656781) (.lf 29808615 30952632)) (.spT (.lf 27652536 27652536) (.lf 29808615 30938070)))))) = true) :=
  ⟨c4_B1b_sub_134, c4_B1b_sub_135, c4_B1b_sub_136⟩
