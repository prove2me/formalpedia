-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P00_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:31:28.008766+00:00
-- url     : https://prove2.me/submissions/defb4428-510c-400d-a61c-aa00c52fed94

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
import Definitions.hex_f8.hex_aa.Def_YuHalf_Cert_Data_C4_B8_Base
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

private theorem c4_B8_sub_13_p0 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13886700 27683299) (.lf 17091323 34059164)) (.spT (.lf 13745511 27350783) (.lf 16958317 33743274))) (.spC (.spT (.lf 13605675 27054355) (.lf 16826342 33429961)) (.spT (.lf 13434578 26744130) (.lf 16695397 33135337)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_13_p1 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13343455 26431471) (.lf 16582158 32844103)) (.spT (.lf 13252507 26136361) (.lf 16469135 32569617))) (.spC (.spT (.lf 13162440 25908101) (.lf 16357207 32297635)) (.spT (.lf 13072725 25696817) (.lf 16245716 32042800)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_13_p2 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12985195 25364723) (.lf 16136942 31794286)) (.spT (.lf 12783999 25025550) (.lf 16042665 31542883))) (.spC (.spT (.lf 12703007 24824643) (.lf 15941029 31300686)) (.spT (.lf 12622647 24640652) (.lf 15840185 31075727)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_13_p3 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12548999 24446565) (.lf 15747764 30844094)) (.spT (.lf 12475614 24261421) (.lf 15655672 30621538))) (.spC (.spT (.lf 12402798 24077417) (.lf 15564295 30400412)) (.spT (.lf 12100348 23669016) (.lf 15488446 30203204)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_13_p4 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12143860 23624858) (.lf 15390238 29997378)) (.spT (.lf 11976748 23334931) (.lf 15330238 29802375))) (.spC (.spT (.lf 11906662 23178270) (.lf 15240528 29607868)) (.spT (.lf 11848638 23016498) (.lf 15166256 29414762)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_13_p5 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11779744 22876897) (.lf 15078072 29237959)) (.spT (.lf 11733819 22725345) (.lf 15019288 29061607))) (.spC (.spT (.lf 11548613 22470216) (.lf 14931541 28886112)) (.spT (.lf 11503590 22204394) (.lf 14873328 28711475)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_13_p6 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11448595 22063770) (.lf 14802224 28539743)) (.spT (.lf 11392802 21936631) (.lf 14730088 28381044))) (.spC (.spT (.lf 11233862 21818348) (.lf 14672800 28237698)) (.spT (.lf 11179170 21678156) (.lf 14601365 28066253)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_13_p7 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11134901 21545673) (.lf 14543544 27908473)) (.spT (.lf 11091490 21202372) (.lf 14486844 27766723))) (.spC (.spT (.lf 11043032 21090512) (.lf 14423552 27626184)) (.spT (.lf 11005342 20972170) (.lf 14374325 27485535)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_13 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 13886700 27683299) (.lf 17091323 34059164)) (.spT (.lf 13745511 27350783) (.lf 16958317 33743274))) (.spC (.spT (.lf 13605675 27054355) (.lf 16826342 33429961)) (.spT (.lf 13434578 26744130) (.lf 16695397 33135337)))) (.spC (.spC (.spT (.lf 13343455 26431471) (.lf 16582158 32844103)) (.spT (.lf 13252507 26136361) (.lf 16469135 32569617))) (.spC (.spT (.lf 13162440 25908101) (.lf 16357207 32297635)) (.spT (.lf 13072725 25696817) (.lf 16245716 32042800))))) (.spC (.spC (.spC (.spT (.lf 12985195 25364723) (.lf 16136942 31794286)) (.spT (.lf 12783999 25025550) (.lf 16042665 31542883))) (.spC (.spT (.lf 12703007 24824643) (.lf 15941029 31300686)) (.spT (.lf 12622647 24640652) (.lf 15840185 31075727)))) (.spC (.spC (.spT (.lf 12548999 24446565) (.lf 15747764 30844094)) (.spT (.lf 12475614 24261421) (.lf 15655672 30621538))) (.spC (.spT (.lf 12402798 24077417) (.lf 15564295 30400412)) (.spT (.lf 12100348 23669016) (.lf 15488446 30203204)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12143860 23624858) (.lf 15390238 29997378)) (.spT (.lf 11976748 23334931) (.lf 15330238 29802375))) (.spC (.spT (.lf 11906662 23178270) (.lf 15240528 29607868)) (.spT (.lf 11848638 23016498) (.lf 15166256 29414762)))) (.spC (.spC (.spT (.lf 11779744 22876897) (.lf 15078072 29237959)) (.spT (.lf 11733819 22725345) (.lf 15019288 29061607))) (.spC (.spT (.lf 11548613 22470216) (.lf 14931541 28886112)) (.spT (.lf 11503590 22204394) (.lf 14873328 28711475))))) (.spC (.spC (.spC (.spT (.lf 11448595 22063770) (.lf 14802224 28539743)) (.spT (.lf 11392802 21936631) (.lf 14730088 28381044))) (.spC (.spT (.lf 11233862 21818348) (.lf 14672800 28237698)) (.spT (.lf 11179170 21678156) (.lf 14601365 28066253)))) (.spC (.spC (.spT (.lf 11134901 21545673) (.lf 14543544 27908473)) (.spT (.lf 11091490 21202372) (.lf 14486844 27766723))) (.spC (.spT (.lf 11043032 21090512) (.lf 14423552 27626184)) (.spT (.lf 11005342 20972170) (.lf 14374325 27485535))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) c4_B8_sub_13_p0 c4_B8_sub_13_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) c4_B8_sub_13_p2 c4_B8_sub_13_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) c4_B8_sub_13_p4 c4_B8_sub_13_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) c4_B8_sub_13_p6 c4_B8_sub_13_p7)))

private theorem c4_B8_sub_14_p0 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10961313 20866653) (.lf 14316817 27353961)) (.spT (.lf 10918579 20752404) (.lf 14261001 27214421))) (.spC (.spT (.lf 10870711 20648714) (.lf 14198480 27082400)) (.spT (.lf 10723063 20442439) (.lf 14150021 26964714)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_14_p1 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10681254 20329946) (.lf 14094851 26826791)) (.spT (.lf 10639612 20231636) (.lf 14039901 26703152))) (.spC (.spT (.lf 10608522 20113811) (.lf 13998875 26566417)) (.spT (.lf 10572333 20026670) (.lf 13951120 26457264)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_14_p2 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 10427689 19831312) (.lf 13903585 26348618)) (.spT (.spC (.lf 10397199 19728407) (.lf 10397199 19728407)) (.lf 13862931 26226657))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_14_p3 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 10356664 19645648) (.spT (.lf 8665978 16345347) (.lf 10366778 19584965))) (.lf 13808885 26118563)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_14_p4 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8644829 16298200) (.lf 10341478 19529912)) (.spT (.lf 8623754 16250615) (.lf 10316267 19474448))) (.lf 13768469 26004051)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_14_p5 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8606984 16203967) (.lf 10296205 19421531)) (.spT (.lf 8581768 16153065) (.lf 10266040 19361202))) (.lf 13728273 25903582)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_14_p6 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8565056 16031454) (.lf 10246048 19313391)) (.spT (.lf 8544104 15979329) (.lf 10220984 19253238))) (.lf 13688132 25796539)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_14_p7 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8527473 15931275) (.lf 10201090 19198812)) (.spT (.lf 8422955 15890920) (.lf 10171116 19148856))) (.lf 13641418 25689809)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_14_p8 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8402422 15834982) (.lf 10146320 19084975)) (.spT (.lf 8394168 15798307) (.lf 10136353 19045107))) (.lf 13608162 25596693)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_14 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 10961313 20866653) (.lf 14316817 27353961)) (.spT (.lf 10918579 20752404) (.lf 14261001 27214421))) (.spC (.spT (.lf 10870711 20648714) (.lf 14198480 27082400)) (.spT (.lf 10723063 20442439) (.lf 14150021 26964714)))) (.spC (.spC (.spT (.lf 10681254 20329946) (.lf 14094851 26826791)) (.spT (.lf 10639612 20231636) (.lf 14039901 26703152))) (.spC (.spT (.lf 10608522 20113811) (.lf 13998875 26566417)) (.spT (.lf 10572333 20026670) (.lf 13951120 26457264))))) (.spC (.spC (.spC (.spT (.lf 10427689 19831312) (.lf 13903585 26348618)) (.spT (.spC (.lf 10397199 19728407) (.lf 10397199 19728407)) (.lf 13862931 26226657))) (.spC (.spT (.spC (.lf 10356664 19645648) (.spT (.lf 8665978 16345347) (.lf 10366778 19584965))) (.lf 13808885 26118563)) (.spT (.spC (.spT (.lf 8644829 16298200) (.lf 10341478 19529912)) (.spT (.lf 8623754 16250615) (.lf 10316267 19474448))) (.lf 13768469 26004051)))) (.spC (.spC (.spT (.spC (.spT (.lf 8606984 16203967) (.lf 10296205 19421531)) (.spT (.lf 8581768 16153065) (.lf 10266040 19361202))) (.lf 13728273 25903582)) (.spT (.spC (.spT (.lf 8565056 16031454) (.lf 10246048 19313391)) (.spT (.lf 8544104 15979329) (.lf 10220984 19253238))) (.lf 13688132 25796539))) (.spC (.spT (.spC (.spT (.lf 8527473 15931275) (.lf 10201090 19198812)) (.spT (.lf 8422955 15890920) (.lf 10171116 19148856))) (.lf 13641418 25689809)) (.spT (.spC (.spT (.lf 8402422 15834982) (.lf 10146320 19084975)) (.spT (.lf 8394168 15798307) (.lf 10136353 19045107))) (.lf 13608162 25596693)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) c4_B8_sub_14_p0 c4_B8_sub_14_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩) (by decide +kernel) c4_B8_sub_14_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩) (by decide +kernel) c4_B8_sub_14_p3 c4_B8_sub_14_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩) (by decide +kernel) c4_B8_sub_14_p5 c4_B8_sub_14_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩) (by decide +kernel) c4_B8_sub_14_p7 c4_B8_sub_14_p8))))

private theorem c4_B8_sub_15_p0 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8374740 15754342) (.lf 10112894 18993628)) (.spT (.lf 8358287 15711035) (.lf 10093026 18943958))) (.lf 13563331 25493828)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_15_p1 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8333835 15670173) (.lf 10063499 18893638)) (.spT (.lf 8317430 15548527) (.lf 10043689 18844113))) (.lf 13523653 25394632)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_15_p2 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8293098 15498158) (.lf 10014307 18784103)) (.spT (.lf 8276741 15465135) (.lf 9994555 18744599))) (.lf 13484090 25295707)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_15_p3 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8260303 15415281) (.lf 9974706 18688232)) (.spT (.lf 8244326 15383025) (.lf 9955412 18649645))) (.lf 13451218 25203666)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_15_p4 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8158380 15332553) (.lf 9945454 18595905)) (.spT (.lf 8142600 15300391) (.lf 9926217 18557431))) (.lf 13411771 25111468)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_15_p5 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8117674 15258384) (.lf 9895831 18505454)) (.spT (.lf 8097788 15145580) (.lf 9871589 18461817))) (.lf 13379060 25019876)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_15_p6 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8087177 15105043) (.lf 9858653 18416934)) (.spT (.lf 8071473 15063616) (.lf 9839510 18369076))) (.lf 13346348 24928411)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_15_p7 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8055701 15026828) (.lf 9820283 18325829)) (.spT (.lf 8040044 14985522) (.lf 9801196 18278112))) (.lf 13307324 24837354)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_15_p8 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8020454 14948883) (.lf 9777315 18233450)) (.spT (.lf 8008745 14910858) (.lf 9763041 18190629))) (.lf 13268439 24759252)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_15_p9 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7993133 14869032) (.lf 9744010 18142410)) (.spT (.lf 7977552 14837424) (.lf 9725016 18104422))) (.lf 13242575 24668726)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_15_p10 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7954211 14798217) (.lf 9696562 18055655)) (.spT (.lf 7908603 14725680) (.lf 9687092 18017778))) (.lf 13203829 24591285)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_15_p11 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7923185 14689753) (.lf 9658740 17972215)) (.spT (.lf 7877740 14650436) (.lf 9649289 17929687))) (.lf 13178065 24513994)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_15_p12 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7862443 14619440) (.lf 9630552 17892323)) (.spT (.lf 7847057 14583440) (.lf 9611706 17849918))) (.lf 13139607 24424433)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_15_p13 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7831745 14511767) (.lf 9592951 17809344)) (.spT (.lf 7816389 14471209) (.lf 9574142 17762320))) (.lf 13113969 24347519)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_15_p14 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7801145 14441977) (.lf 9555469 17726670)) (.spT (.lf 7789650 14409271) (.lf 9541390 17689124))) (.lf 13088393 24270866)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_15_p15 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7741118 14375458) (.lf 9527529 17650546)) (.spT (.lf 7725909 14302633) (.lf 9508811 17608430))) (.lf 13050123 24194326)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_15 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8374740 15754342) (.lf 10112894 18993628)) (.spT (.lf 8358287 15711035) (.lf 10093026 18943958))) (.lf 13563331 25493828)) (.spT (.spC (.spT (.lf 8333835 15670173) (.lf 10063499 18893638)) (.spT (.lf 8317430 15548527) (.lf 10043689 18844113))) (.lf 13523653 25394632))) (.spC (.spT (.spC (.spT (.lf 8293098 15498158) (.lf 10014307 18784103)) (.spT (.lf 8276741 15465135) (.lf 9994555 18744599))) (.lf 13484090 25295707)) (.spT (.spC (.spT (.lf 8260303 15415281) (.lf 9974706 18688232)) (.spT (.lf 8244326 15383025) (.lf 9955412 18649645))) (.lf 13451218 25203666)))) (.spC (.spC (.spT (.spC (.spT (.lf 8158380 15332553) (.lf 9945454 18595905)) (.spT (.lf 8142600 15300391) (.lf 9926217 18557431))) (.lf 13411771 25111468)) (.spT (.spC (.spT (.lf 8117674 15258384) (.lf 9895831 18505454)) (.spT (.lf 8097788 15145580) (.lf 9871589 18461817))) (.lf 13379060 25019876))) (.spC (.spT (.spC (.spT (.lf 8087177 15105043) (.lf 9858653 18416934)) (.spT (.lf 8071473 15063616) (.lf 9839510 18369076))) (.lf 13346348 24928411)) (.spT (.spC (.spT (.lf 8055701 15026828) (.lf 9820283 18325829)) (.spT (.lf 8040044 14985522) (.lf 9801196 18278112))) (.lf 13307324 24837354))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8020454 14948883) (.lf 9777315 18233450)) (.spT (.lf 8008745 14910858) (.lf 9763041 18190629))) (.lf 13268439 24759252)) (.spT (.spC (.spT (.lf 7993133 14869032) (.lf 9744010 18142410)) (.spT (.lf 7977552 14837424) (.lf 9725016 18104422))) (.lf 13242575 24668726))) (.spC (.spT (.spC (.spT (.lf 7954211 14798217) (.lf 9696562 18055655)) (.spT (.lf 7908603 14725680) (.lf 9687092 18017778))) (.lf 13203829 24591285)) (.spT (.spC (.spT (.lf 7923185 14689753) (.lf 9658740 17972215)) (.spT (.lf 7877740 14650436) (.lf 9649289 17929687))) (.lf 13178065 24513994)))) (.spC (.spC (.spT (.spC (.spT (.lf 7862443 14619440) (.lf 9630552 17892323)) (.spT (.lf 7847057 14583440) (.lf 9611706 17849918))) (.lf 13139607 24424433)) (.spT (.spC (.spT (.lf 7831745 14511767) (.lf 9592951 17809344)) (.spT (.lf 7816389 14471209) (.lf 9574142 17762320))) (.lf 13113969 24347519))) (.spC (.spT (.spC (.spT (.lf 7801145 14441977) (.lf 9555469 17726670)) (.spT (.lf 7789650 14409271) (.lf 9541390 17689124))) (.lf 13088393 24270866)) (.spT (.spC (.spT (.lf 7741118 14375458) (.lf 9527529 17650546)) (.spT (.lf 7725909 14302633) (.lf 9508811 17608430))) (.lf 13050123 24194326)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩) (by decide +kernel) c4_B8_sub_15_p0 c4_B8_sub_15_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩) (by decide +kernel) c4_B8_sub_15_p2 c4_B8_sub_15_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩) (by decide +kernel) c4_B8_sub_15_p4 c4_B8_sub_15_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩) (by decide +kernel) c4_B8_sub_15_p6 c4_B8_sub_15_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩) (by decide +kernel) c4_B8_sub_15_p8 c4_B8_sub_15_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩) (by decide +kernel) c4_B8_sub_15_p10 c4_B8_sub_15_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩) (by decide +kernel) c4_B8_sub_15_p12 c4_B8_sub_15_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩) (by decide +kernel) c4_B8_sub_15_p14 c4_B8_sub_15_p15))))

private theorem c4_B8_sub_16_p0 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 29603405 58653925) (.lf 29603405 58653925)) (.spC (.lf 28863320 56661388) (.lf 28863320 56661388))) (.spC (.spC (.lf 28362732 55103785) (.lf 28362732 55103785)) (.spC (.lf 28032932 53894521) (.lf 28032932 53894521)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_16_p1 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 27715673 52862378) (.lf 27715673 52862378)) (.spC (.lf 27499987 52026594) (.lf 27499987 52026594))) (.spC (.spC (.lf 27340103 51332720) (.lf 27340103 51332720)) (.spC (.lf 27233514 50746480) (.lf 27233514 50746480)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_16 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 29603405 58653925) (.lf 29603405 58653925)) (.spC (.lf 28863320 56661388) (.lf 28863320 56661388))) (.spC (.spC (.lf 28362732 55103785) (.lf 28362732 55103785)) (.spC (.lf 28032932 53894521) (.lf 28032932 53894521)))) (.spC (.spC (.spC (.lf 27715673 52862378) (.lf 27715673 52862378)) (.spC (.lf 27499987 52026594) (.lf 27499987 52026594))) (.spC (.spC (.lf 27340103 51332720) (.lf 27340103 51332720)) (.spC (.lf 27233514 50746480) (.lf 27233514 50746480))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B8_sub_16_p0 c4_B8_sub_16_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 13886700 27683299) (.lf 17091323 34059164)) (.spT (.lf 13745511 27350783) (.lf 16958317 33743274))) (.spC (.spT (.lf 13605675 27054355) (.lf 16826342 33429961)) (.spT (.lf 13434578 26744130) (.lf 16695397 33135337)))) (.spC (.spC (.spT (.lf 13343455 26431471) (.lf 16582158 32844103)) (.spT (.lf 13252507 26136361) (.lf 16469135 32569617))) (.spC (.spT (.lf 13162440 25908101) (.lf 16357207 32297635)) (.spT (.lf 13072725 25696817) (.lf 16245716 32042800))))) (.spC (.spC (.spC (.spT (.lf 12985195 25364723) (.lf 16136942 31794286)) (.spT (.lf 12783999 25025550) (.lf 16042665 31542883))) (.spC (.spT (.lf 12703007 24824643) (.lf 15941029 31300686)) (.spT (.lf 12622647 24640652) (.lf 15840185 31075727)))) (.spC (.spC (.spT (.lf 12548999 24446565) (.lf 15747764 30844094)) (.spT (.lf 12475614 24261421) (.lf 15655672 30621538))) (.spC (.spT (.lf 12402798 24077417) (.lf 15564295 30400412)) (.spT (.lf 12100348 23669016) (.lf 15488446 30203204)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12143860 23624858) (.lf 15390238 29997378)) (.spT (.lf 11976748 23334931) (.lf 15330238 29802375))) (.spC (.spT (.lf 11906662 23178270) (.lf 15240528 29607868)) (.spT (.lf 11848638 23016498) (.lf 15166256 29414762)))) (.spC (.spC (.spT (.lf 11779744 22876897) (.lf 15078072 29237959)) (.spT (.lf 11733819 22725345) (.lf 15019288 29061607))) (.spC (.spT (.lf 11548613 22470216) (.lf 14931541 28886112)) (.spT (.lf 11503590 22204394) (.lf 14873328 28711475))))) (.spC (.spC (.spC (.spT (.lf 11448595 22063770) (.lf 14802224 28539743)) (.spT (.lf 11392802 21936631) (.lf 14730088 28381044))) (.spC (.spT (.lf 11233862 21818348) (.lf 14672800 28237698)) (.spT (.lf 11179170 21678156) (.lf 14601365 28066253)))) (.spC (.spC (.spT (.lf 11134901 21545673) (.lf 14543544 27908473)) (.spT (.lf 11091490 21202372) (.lf 14486844 27766723))) (.spC (.spT (.lf 11043032 21090512) (.lf 14423552 27626184)) (.spT (.lf 11005342 20972170) (.lf 14374325 27485535))))))) = true) ∧
    (evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 10961313 20866653) (.lf 14316817 27353961)) (.spT (.lf 10918579 20752404) (.lf 14261001 27214421))) (.spC (.spT (.lf 10870711 20648714) (.lf 14198480 27082400)) (.spT (.lf 10723063 20442439) (.lf 14150021 26964714)))) (.spC (.spC (.spT (.lf 10681254 20329946) (.lf 14094851 26826791)) (.spT (.lf 10639612 20231636) (.lf 14039901 26703152))) (.spC (.spT (.lf 10608522 20113811) (.lf 13998875 26566417)) (.spT (.lf 10572333 20026670) (.lf 13951120 26457264))))) (.spC (.spC (.spC (.spT (.lf 10427689 19831312) (.lf 13903585 26348618)) (.spT (.spC (.lf 10397199 19728407) (.lf 10397199 19728407)) (.lf 13862931 26226657))) (.spC (.spT (.spC (.lf 10356664 19645648) (.spT (.lf 8665978 16345347) (.lf 10366778 19584965))) (.lf 13808885 26118563)) (.spT (.spC (.spT (.lf 8644829 16298200) (.lf 10341478 19529912)) (.spT (.lf 8623754 16250615) (.lf 10316267 19474448))) (.lf 13768469 26004051)))) (.spC (.spC (.spT (.spC (.spT (.lf 8606984 16203967) (.lf 10296205 19421531)) (.spT (.lf 8581768 16153065) (.lf 10266040 19361202))) (.lf 13728273 25903582)) (.spT (.spC (.spT (.lf 8565056 16031454) (.lf 10246048 19313391)) (.spT (.lf 8544104 15979329) (.lf 10220984 19253238))) (.lf 13688132 25796539))) (.spC (.spT (.spC (.spT (.lf 8527473 15931275) (.lf 10201090 19198812)) (.spT (.lf 8422955 15890920) (.lf 10171116 19148856))) (.lf 13641418 25689809)) (.spT (.spC (.spT (.lf 8402422 15834982) (.lf 10146320 19084975)) (.spT (.lf 8394168 15798307) (.lf 10136353 19045107))) (.lf 13608162 25596693)))))) = true) ∧
    (evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8374740 15754342) (.lf 10112894 18993628)) (.spT (.lf 8358287 15711035) (.lf 10093026 18943958))) (.lf 13563331 25493828)) (.spT (.spC (.spT (.lf 8333835 15670173) (.lf 10063499 18893638)) (.spT (.lf 8317430 15548527) (.lf 10043689 18844113))) (.lf 13523653 25394632))) (.spC (.spT (.spC (.spT (.lf 8293098 15498158) (.lf 10014307 18784103)) (.spT (.lf 8276741 15465135) (.lf 9994555 18744599))) (.lf 13484090 25295707)) (.spT (.spC (.spT (.lf 8260303 15415281) (.lf 9974706 18688232)) (.spT (.lf 8244326 15383025) (.lf 9955412 18649645))) (.lf 13451218 25203666)))) (.spC (.spC (.spT (.spC (.spT (.lf 8158380 15332553) (.lf 9945454 18595905)) (.spT (.lf 8142600 15300391) (.lf 9926217 18557431))) (.lf 13411771 25111468)) (.spT (.spC (.spT (.lf 8117674 15258384) (.lf 9895831 18505454)) (.spT (.lf 8097788 15145580) (.lf 9871589 18461817))) (.lf 13379060 25019876))) (.spC (.spT (.spC (.spT (.lf 8087177 15105043) (.lf 9858653 18416934)) (.spT (.lf 8071473 15063616) (.lf 9839510 18369076))) (.lf 13346348 24928411)) (.spT (.spC (.spT (.lf 8055701 15026828) (.lf 9820283 18325829)) (.spT (.lf 8040044 14985522) (.lf 9801196 18278112))) (.lf 13307324 24837354))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8020454 14948883) (.lf 9777315 18233450)) (.spT (.lf 8008745 14910858) (.lf 9763041 18190629))) (.lf 13268439 24759252)) (.spT (.spC (.spT (.lf 7993133 14869032) (.lf 9744010 18142410)) (.spT (.lf 7977552 14837424) (.lf 9725016 18104422))) (.lf 13242575 24668726))) (.spC (.spT (.spC (.spT (.lf 7954211 14798217) (.lf 9696562 18055655)) (.spT (.lf 7908603 14725680) (.lf 9687092 18017778))) (.lf 13203829 24591285)) (.spT (.spC (.spT (.lf 7923185 14689753) (.lf 9658740 17972215)) (.spT (.lf 7877740 14650436) (.lf 9649289 17929687))) (.lf 13178065 24513994)))) (.spC (.spC (.spT (.spC (.spT (.lf 7862443 14619440) (.lf 9630552 17892323)) (.spT (.lf 7847057 14583440) (.lf 9611706 17849918))) (.lf 13139607 24424433)) (.spT (.spC (.spT (.lf 7831745 14511767) (.lf 9592951 17809344)) (.spT (.lf 7816389 14471209) (.lf 9574142 17762320))) (.lf 13113969 24347519))) (.spC (.spT (.spC (.spT (.lf 7801145 14441977) (.lf 9555469 17726670)) (.spT (.lf 7789650 14409271) (.lf 9541390 17689124))) (.lf 13088393 24270866)) (.spT (.spC (.spT (.lf 7741118 14375458) (.lf 9527529 17650546)) (.spT (.lf 7725909 14302633) (.lf 9508811 17608430))) (.lf 13050123 24194326)))))) = true) ∧
    (evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 29603405 58653925) (.lf 29603405 58653925)) (.spC (.lf 28863320 56661388) (.lf 28863320 56661388))) (.spC (.spC (.lf 28362732 55103785) (.lf 28362732 55103785)) (.spC (.lf 28032932 53894521) (.lf 28032932 53894521)))) (.spC (.spC (.spC (.lf 27715673 52862378) (.lf 27715673 52862378)) (.spC (.lf 27499987 52026594) (.lf 27499987 52026594))) (.spC (.spC (.lf 27340103 51332720) (.lf 27340103 51332720)) (.spC (.lf 27233514 50746480) (.lf 27233514 50746480))))) = true) :=
  ⟨c4_B8_sub_13, c4_B8_sub_14, c4_B8_sub_15, c4_B8_sub_16⟩
